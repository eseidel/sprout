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

struct Tap: Hashable, Codable {
  let x: Int
  let y: Int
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
            reply = try srv.request("tap \(t.x) \(t.y)")
          }
          return (srv, reply)
        }
        server = srv
        show(reply)
        if status.hasPrefix("Building") { status = "Running \(app), \(taps.count) taps replayed" }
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

  func tap(_ t: Tap) {
    guard !busy, server != nil else { return }
    taps.append(t)
    status = "Tap \(t.x), \(t.y)"
    saveSession()
    send("tap \(t.x) \(t.y)")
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
          for t in taps { reply = try srv.request("tap \(t.x) \(t.y)") }
          return reply
        }
        show(reply)
        status = "Undone"
      } catch {
        status = "Error: \(error)"
      }
    }
  }

  func switchApp(_ name: String) {
    guard name != app else { return }
    app = name
    taps = []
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
    for dir in ["apps/\(app)", "Sprout", "Harness"] {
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
