import AppKit
import Foundation

struct Frame {
  let width: Int
  let height: Int
  /// One color index (0–7) per pixel, top row first.
  let pixels: [UInt8]

  /// Parse `frame W H DIGITS`.
  init?(reply: String) {
    let parts = reply.split(separator: " ")
    guard parts.count == 4, parts[0] == "frame", let w = Int(parts[1]), let h = Int(parts[2]),
      parts[3].utf8.count == w * h
    else { return nil }
    width = w
    height = h
    pixels = parts[3].utf8.map { $0 - UInt8(ascii: "0") }
  }

  /// The Logo palette, as the engine's PNG renderer draws it.
  static let palette: [(UInt8, UInt8, UInt8)] = [
    (0, 0, 0), (0, 0, 255), (0, 170, 0), (0, 200, 200),
    (220, 0, 0), (200, 0, 200), (240, 220, 0), (255, 255, 255),
  ]

  var image: CGImage? {
    var rgba = [UInt8]()
    rgba.reserveCapacity(width * height * 4)
    for p in pixels {
      let (r, g, b) = Frame.palette[Int(min(p, 7))]
      rgba += [r, g, b, 255]
    }
    guard let provider = CGDataProvider(data: Data(rgba) as CFData) else { return nil }
    return CGImage(
      width: width, height: height, bitsPerComponent: 8, bitsPerPixel: 32,
      bytesPerRow: width * 4, space: CGColorSpaceCreateDeviceRGB(),
      bitmapInfo: CGBitmapInfo(rawValue: CGImageAlphaInfo.noneSkipLast.rawValue),
      provider: provider, decode: nil, shouldInterpolate: false, intent: .defaultIntent)
  }
}

/// One promise and what checking it found (from `serve --check`).
struct PromiseResult: Decodable, Identifiable {
  let text: String
  let fn: String
  /// "broken", "holds" (in every state explored) or "proved" (every reachable state explored).
  let status: String
  let taps: String?
  let why: String?
  let states: Int?
  var id: String { fn }

  /// The counterexample as server requests: `tap X Y`, or `reply K I` for a server reply
  /// (`r:K:I`).
  var steps: [String] {
    (taps ?? "").split(separator: " ").compactMap { tok in
      if tok.hasPrefix("r:") {
        let ki = tok.dropFirst(2).split(separator: ":")
        return ki.count == 2 ? "reply \(ki[0]) \(ki[1])" : nil
      }
      let xy = tok.split(separator: ",").compactMap { Int($0) }
      return xy.count == 2 ? "tap \(xy[0]) \(xy[1])" : nil
    }
  }
}

/// One step of the session: a tap, or (`Tap.tick`) time passing at the stand-in servers.
/// One distinct screen the app can show, and the steps that reach it (`serve --screens`).
struct ScreenShot: Decodable, Identifiable {
  let steps: String
  let frame: String
  var id: String { steps + frame.prefix(0) }
  var image: CGImage? { Frame(reply: frame)?.image }
  var requests: [String] {
    PromiseResult(text: "", fn: "", status: "", taps: steps, why: nil, states: nil).steps
  }
}

struct Tap: Hashable, Codable {
  let x: Int
  let y: Int

  static let tick = Tap(x: -1, y: -1)
  var isTick: Bool { self == Tap.tick }
  var request: String { isTick ? "tick" : "tap \(x) \(y)" }
  var label: String { isTick ? "time passes" : "\(x), \(y)" }
}

/// The harness's state: the running app, the taps since launch, and the build.
///
/// The tap log is the session: reloading after an edit rebuilds the server and replays
/// the taps, so the app comes back in the state you left it. It is also written to
/// `out/session.json`, where an agent can read what you did.
@MainActor
final class Model: ObservableObject {
  @Published var frame: Frame?
  @Published var taps: [Tap] = []
  @Published var status = "Starting"
  /// A build failure or an error from the app (parse, init, view or a tap).
  @Published var problem = ""
  @Published var busy = false
  @Published var apps: [String] = []
  @Published var app: String
  @Published var promises: [PromiseResult] = []
  /// What the promise checker or agent is doing, if anything.
  @Published var promiseStatus = ""

  let repo: URL
  private var server: Server?
  private let queue = DispatchQueue(label: "harness.server")
  private var lastSeen = Date.distantPast
  private var timer: Timer?

  init(repo: URL, app: String, taps: [Tap]) {
    self.repo = repo
    self.app = app
    self.taps = taps
  }

  /// Every directory under apps/ holding .sprout files.
  func listApps() -> [String] {
    let dir = repo.appendingPathComponent("apps")
    let names = (try? FileManager.default.contentsOfDirectory(atPath: dir.path)) ?? []
    return names.filter { name in
      let files = (try? FileManager.default.contentsOfDirectory(
        atPath: dir.appendingPathComponent(name).path)) ?? []
      return files.contains { $0.hasSuffix(".sprout") }
    }.sorted()
  }

  var binary: URL { repo.appendingPathComponent(".lake/build/bin/serve") }

  func start() {
    lastSeen = latestSourceChange()
    reload()
    timer = Timer.scheduledTimer(withTimeInterval: 1, repeats: true) { [weak self] _ in
      Task { @MainActor in self?.watch() }
    }
    startClock()
  }

  /// Off the main thread.
  private func background<T>(_ body: @escaping () throws -> T) async throws -> T {
    try await withCheckedThrowingContinuation { cont in
      queue.async { cont.resume(with: Result { try body() }) }
    }
  }

  /// Rebuild the server, restart it, and replay the session's taps.
  func reload() {
    guard !busy else { return }
    busy = true
    status = "Building"
    let repo = self.repo, binary = self.binary, app = self.app, taps = self.taps
    let old = server
    Task {
      defer { busy = false }
      let (code, out) = (try? await background { run(["lake", "build", "serve"], cwd: repo) })
        ?? (-1, "build did not run")
      if code != 0 {
        problem = out
        status = "Build failed: still showing the last good build"
        return
      }
      problem = ""
      apps = listApps()
      do {
        let (srv, reply) = try await background {
          old?.stop()
          let srv = try Server(binary: binary, args: ["apps/\(app)"], cwd: repo)
          var reply = try srv.request("reset")
          for t in taps where !reply.hasPrefix("error") {
            reply = try srv.request(t.request)
          }
          return (srv, reply)
        }
        server = srv
        show(reply)
        if status.hasPrefix("Building") { status = "Running \(app), \(taps.count) taps replayed" }
        checkPromises()
      } catch {
        status = "Error: \(error)"
      }
    }
  }

  private func show(_ reply: String) {
    if let f = Frame(reply: reply) {
      frame = f
      problem = ""
    } else if reply.hasPrefix("error ") {
      problem = String(reply.dropFirst(6))
    } else {
      problem = reply
    }
  }

  private func send(_ line: String) {
    guard let srv = server else { return }
    Task {
      do {
        let reply = try await background { try srv.request(line) }
        show(reply)
      } catch {
        status = "Error: \(error)"
      }
    }
  }

  /// Whether the stand-in servers' clock runs (every few seconds, time passes).
  @Published var live = true

  /// Does the app talk to a server? Then its clock is worth running.
  var usesServers: Bool {
    let dir = repo.appendingPathComponent("apps/\(app)")
    let files = (try? FileManager.default.contentsOfDirectory(atPath: dir.path)) ?? []
    return files.contains { name in
      guard name.hasSuffix(".sprout"),
        let src = try? String(contentsOf: dir.appendingPathComponent(name), encoding: .utf8)
      else { return false }
      return src.contains("\nuses ") || src.hasPrefix("uses ")
    }
  }

  private var clock: Timer?

  func startClock() {
    clock = Timer.scheduledTimer(withTimeInterval: 4, repeats: true) { [weak self] _ in
      Task { @MainActor in
        guard let self, self.live, !self.busy, self.usesServers else { return }
        self.tap(.tick)
      }
    }
  }

  func tap(_ t: Tap) {
    guard !busy, server != nil else { return }
    taps.append(t)
    status = t.isTick ? "Time passes at the bank" : "Tap \(t.x), \(t.y)"
    saveSession()
    send(t.request)
  }

  func reset() {
    taps = []
    status = "Reset"
    saveSession()
    send("reset")
  }

  /// Drop the last tap: restart from launch and replay the rest.
  func undo() {
    guard !taps.isEmpty, let srv = server else { return }
    taps.removeLast()
    saveSession()
    let taps = self.taps
    Task {
      do {
        let reply = try await background {
          var reply = try srv.request("reset")
          for t in taps { reply = try srv.request(t.request) }
          return reply
        }
        show(reply)
        status = "Undone"
      } catch {
        status = "Error: \(error)"
      }
    }
  }

  /// Check every promise against every reachable state, in the background.
  func checkPromises() {
    let repo = self.repo, binary = self.binary, app = self.app
    promiseStatus = "Checking promises…"
    let started = Date()
    Task {
      let (code, out) = (try? await background { run([binary.path, "--check", "apps/\(app)", "--limit", "10000"], cwd: repo) })
        ?? (-1, "check did not run")
      guard app == self.app else { return }
      let file = repo.appendingPathComponent("out/promises.json")
      if code == 0, let data = try? Data(contentsOf: file),
        let results = try? JSONDecoder().decode([PromiseResult].self, from: data)
      {
        promises = results
        let secs = String(format: "%.1f", Date().timeIntervalSince(started))
        promiseStatus = "Checked in \(secs) s"
      } else {
        promiseStatus = "Check failed: \(out.prefix(300))"
      }
    }
  }

  /// The slow step: build the app's Lean proofs and mark the promises they prove.
  func prove() {
    let repo = self.repo, app = self.app
    promiseStatus = "Proving…"
    let started = Date()
    Task {
      let (code, out) = (try? await background {
        run([repo.appendingPathComponent("tools/prove").path, app], cwd: repo)
      }) ?? (-1, "prover did not run")
      let secs = String(format: "%.0f", Date().timeIntervalSince(started))
      let file = repo.appendingPathComponent("out/promises.json")
      if code == 0, let data = try? Data(contentsOf: file),
        let results = try? JSONDecoder().decode([PromiseResult].self, from: data)
      {
        promises = results
        let n = results.filter { $0.status == "proved" }.count
        promiseStatus = "Proved \(n) of \(results.count) in \(secs) s"
      } else {
        promiseStatus = "Not proved: \(out.prefix(400))"
      }
    }
  }

  /// Hand a request, in English, to an agent that changes the app (`tools/change`).
  func ask(_ text: String) {
    let repo = self.repo, app = self.app
    promiseStatus = "Agent is working on: \(text)"
    let started = Date()
    Task {
      let (code, out) = (try? await background {
        run([repo.appendingPathComponent("tools/change").path, app, text], cwd: repo)
      }) ?? (-1, "agent did not run")
      let secs = String(format: "%.0f", Date().timeIntervalSince(started))
      let lines = out.split(separator: "\n").filter { !$0.hasPrefix("Warning") && !$0.isEmpty }
      let said = lines.suffix(8).joined(separator: "\n")
      promiseStatus = code == 0 ? "Agent (\(secs) s):\n\(said)" : "Agent failed: \(out.suffix(300))"
      checkPromises()
    }
  }

  @Published var screens: [ScreenShot] = []
  @Published var findingScreens = false

  /// Find every distinct screen the app can show (`tools/screens`).
  func loadScreens() {
    let repo = self.repo, app = self.app
    findingScreens = true
    Task {
      defer { findingScreens = false }
      let (code, out) = (try? await background {
        run([repo.appendingPathComponent("tools/screens").path, app], cwd: repo)
      }) ?? (-1, "did not run")
      if code == 0, let data = try? Data(contentsOf: repo.appendingPathComponent("out/screens.json")),
        let ss = try? JSONDecoder().decode([ScreenShot].self, from: data)
      {
        screens = ss
      } else {
        screens = []
        promiseStatus = "Screens failed: \(out.suffix(300))"
      }
    }
  }

  /// Go to one of those screens, replaying the steps that reach it.
  func show(_ s: ScreenShot, number: Int) {
    replaySteps(s.requests, done: "Screen \(number)")
  }

  /// Replay a counterexample from launch, one tap at a time, so you can watch it break.
  func replay(_ p: PromiseResult) {
    replaySteps(p.steps, done: "Broke: \(p.text)")
  }

  func replaySteps(_ steps: [String], done: String) {
    guard let srv = server, !busy else { return }
    busy = true
    taps = []
    status = "Replaying \(steps.count) steps"
    Task {
      defer { busy = false }
      do {
        _ = try await background { try srv.request("fake off") }
        show(try await background { try srv.request("reset") })
        for line in steps {
          let reply = try await background { try srv.request(line) }
          let parts = line.split(separator: " ")
          if parts.first == "tap", parts.count == 3, let x = Int(parts[1]), let y = Int(parts[2]) {
            taps.append(Tap(x: x, y: y))
          }
          show(reply)
          if done.hasPrefix("Broke") {
            try await Task.sleep(nanoseconds: steps.count > 40 ? 30_000_000 : 150_000_000)
          }
        }
        _ = try await background { try srv.request("fake on") }
        saveSession()
        status = "\(done) (\(steps.count) steps)"
      } catch {
        status = "Error: \(error)"
      }
    }
  }

  func switchApp(_ name: String) {
    guard name != app else { return }
    app = name
    taps = []
    promises = []
    saveSession()
    reload()
  }

  private func saveSession() {
    struct Session: Codable {
      let app: String
      let taps: [[Int]]
    }
    let dir = repo.appendingPathComponent("out")
    try? FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
    let enc = JSONEncoder()
    enc.outputFormatting = [.prettyPrinted]
    if let data = try? enc.encode(Session(app: app, taps: taps.map { [$0.x, $0.y] })) {
      try? data.write(to: dir.appendingPathComponent("session.json"))
    }
  }

  /// Reload when a Lean source changes.
  private func watch() {
    let latest = latestSourceChange()
    if latest > lastSeen && !busy {
      lastSeen = latest
      reload()
    }
  }

  private func latestSourceChange() -> Date {
    var latest = Date.distantPast
    let fm = FileManager.default
    for dir in ["apps/\(app)", "servers", "Sprout", "Promises", "Harness"] {
      guard let e = fm.enumerator(
        at: repo.appendingPathComponent(dir), includingPropertiesForKeys: [.contentModificationDateKey])
      else { continue }
      for case let url as URL in e where ["lean", "sprout"].contains(url.pathExtension) {
        if let d = try? url.resourceValues(forKeys: [.contentModificationDateKey])
          .contentModificationDate, d > latest
        {
          latest = d
        }
      }
    }
    return latest
  }
}
