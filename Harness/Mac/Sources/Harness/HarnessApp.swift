import AppKit
import SwiftUI

/// A window that runs a sprout app: it shows the app's screen, turns each click into a
/// tap on the pixel under it, and reloads when the app's source changes.
///
///     swift run --package-path Harness/Mac Harness [--app bank-messages] [--taps "X,Y X,Y"] [--repo PATH]
@main
struct HarnessApp: App {
  @StateObject private var model: Model

  init() {
    var repo: URL?
    var app = "bank-messages"
    var taps: [Tap] = []
    var args = Array(CommandLine.arguments.dropFirst())
    while !args.isEmpty {
      let a = args.removeFirst()
      switch a {
      case "--repo" where !args.isEmpty: repo = URL(fileURLWithPath: args.removeFirst())
      case "--app" where !args.isEmpty: app = args.removeFirst()
      case "--taps" where !args.isEmpty:
        taps = args.removeFirst().split(separator: " ").compactMap { pair in
          let xy = pair.split(separator: ",").compactMap { Int($0) }
          return xy.count == 2 ? Tap(x: xy[0], y: xy[1]) : nil
        }
      default: break
      }
    }
    _model = StateObject(
      wrappedValue: Model(repo: repo ?? findRepo(), app: app, taps: taps))
    NSApplication.shared.setActivationPolicy(.regular)
    NSApplication.shared.applicationIconImage = sproutIcon()
    NSApplication.shared.activate(ignoringOtherApps: true)
  }

  var body: some Scene {
    WindowGroup("Sprout") {
      ContentView(model: model).onAppear { model.start() }
    }
    .windowResizability(.contentSize)
    .commands {
      CommandMenu("App") {
        Button("Reload") { model.reload() }.keyboardShortcut("r")
        Button("Undo Tap") { model.undo() }.keyboardShortcut("z")
        Button("Reset") { model.reset() }.keyboardShortcut("r", modifiers: [.command, .shift])
      }
    }
  }
}

/// The Dock icon: a pixel sprout on a rounded green tile, drawn here so the window
/// doesn't show the generic executable icon.
func sproutIcon() -> NSImage {
  let art = [
    "................",
    "................",
    "..........###...",
    ".........#####..",
    "...##....#####..",
    "..####....###...",
    "..#####...#.....",
    "...####..#......",
    ".....##.#.......",
    "......###.......",
    ".......#........",
    ".......#........",
    ".......#........",
    "....#######.....",
    "....#######.....",
    "................",
  ]
  let size: CGFloat = 512
  return NSImage(size: NSSize(width: size, height: size), flipped: true) { rect in
    let inset = rect.insetBy(dx: 40, dy: 40)
    NSColor(calibratedRed: 0.13, green: 0.55, blue: 0.27, alpha: 1).setFill()
    NSBezierPath(roundedRect: inset, xRadius: 90, yRadius: 90).fill()
    let px = inset.width / 16
    for (row, line) in art.enumerated() {
      for (col, ch) in line.enumerated() where ch == "#" {
        // Leaves light green, stem and pot white.
        (row < 10 ? NSColor(calibratedRed: 0.75, green: 0.95, blue: 0.55, alpha: 1) : NSColor.white).setFill()
        NSRect(x: inset.minX + CGFloat(col) * px, y: inset.minY + CGFloat(row) * px,
          width: px, height: px).fill()
      }
    }
    return true
  }
}

/// The repo: the first directory up from here (or from the binary) with a
/// lakefile.
func findRepo() -> URL {
  let fm = FileManager.default
  let starts = [
    URL(fileURLWithPath: fm.currentDirectoryPath),
    URL(fileURLWithPath: CommandLine.arguments[0]).deletingLastPathComponent(),
  ]
  for start in starts {
    var dir = start.standardizedFileURL
    while dir.path != "/" {
      if fm.fileExists(atPath: dir.appendingPathComponent("lakefile.toml").path) { return dir }
      dir.deleteLastPathComponent()
    }
  }
  return starts[0]
}

struct ContentView: View {
  @ObservedObject var model: Model
  @State private var hover: Tap?
  @State private var newPromise = ""
  @State private var showScreens = false
  var scale: CGFloat { (model.frame?.height ?? 80) > 100 ? 4 : 6 }

  var body: some View {
    HStack(alignment: .top, spacing: 16) {
      screen
      sidebar.frame(width: 360)
    }
    .padding(16)
    .sheet(isPresented: $showScreens) { ScreensView(model: model, shown: $showScreens) }
  }


  @ViewBuilder var screen: some View {
    if let f = model.frame, let img = f.image {
      let w = CGFloat(f.width) * scale
      let h = CGFloat(f.height) * scale
      Image(decorative: img, scale: 1)
        .resizable()
        .interpolation(.none)
        .frame(width: w, height: h)
        .border(Color.gray)
        .opacity(model.busy ? 0.6 : 1)
        .onTapGesture { loc in
          if let t = pixel(loc, f) { model.tap(t) }
        }
        .onContinuousHover { phase in
          switch phase {
          case .active(let loc): hover = pixel(loc, f)
          case .ended: hover = nil
          }
        }
    } else {
      Rectangle().fill(Color.gray.opacity(0.2))
        .frame(width: 48 * scale, height: 80 * scale)
        .overlay(Text(model.busy ? "Building…" : "No frame"))
    }
  }

  /// The pixel under a point in the screen view, `y` up.
  func pixel(_ loc: CGPoint, _ f: Frame) -> Tap? {
    let x = Int(loc.x / scale)
    let row = Int(loc.y / scale)
    guard x >= 0, x < f.width, row >= 0, row < f.height else { return nil }
    return Tap(x: x, y: f.height - 1 - row)
  }

  var promisesView: some View {
    VStack(alignment: .leading, spacing: 6) {
      HStack {
        Text("Promises").font(.subheadline)
        Spacer()
        Button("Prove") { model.prove() }.controlSize(.small)
      }
      let shown = model.promises.filter { $0.fn != "never_crashes" || $0.status == "broken" }
      let mine = model.promises.filter { $0.fn != "never_crashes" }
      Text("\(mine.count) promises: \(mine.filter { $0.status == "broken" }.count) broken, \(mine.filter { $0.status == "proved" }.count) proved")
        .font(.caption).foregroundStyle(.secondary)
      DisclosureGroup("Show") {
      ForEach(shown) { p in
        HStack(alignment: .top, spacing: 6) {
          Text(p.status == "broken" ? "✗" : p.status == "proved" ? "✓" : "◐")
            .foregroundStyle(p.status == "broken" ? .red : p.status == "proved" ? .green : .orange)
          VStack(alignment: .leading, spacing: 2) {
            Text(p.text).font(.callout)
            if p.status == "broken" {
              Button("Show me (\(p.steps.count) steps)") { model.replay(p) }
                .controlSize(.small).disabled(model.busy)
            } else if let n = p.states {
              Text(p.status == "proved" ? "Proved for every sequence of taps"
                : "Holds in \(n) states explored; not proved")
                .font(.caption).foregroundStyle(.secondary)
            }
          }
        }
      }
      }
      .font(.caption)
      HStack {
        TextField("Ask for a change", text: $newPromise, axis: .vertical).onSubmit(ask)
        Button("Ask", action: ask).disabled(newPromise.isEmpty)
      }
      Text(model.promiseStatus).font(.caption).foregroundStyle(.secondary)
        .fixedSize(horizontal: false, vertical: true)
    }
  }

  func ask() {
    guard !newPromise.isEmpty else { return }
    model.ask(newPromise)
    newPromise = ""
  }

  var sidebar: some View {
    VStack(alignment: .leading, spacing: 10) {
      if model.apps.count > 1 {
        Picker("App", selection: Binding(get: { model.app }, set: { model.switchApp($0) })) {
          ForEach(model.apps, id: \.self) { Text($0) }
        }
      } else {
        Text(model.app).font(.headline)
      }
      HStack {
        Button("Reset") { model.reset() }
        Button("Undo") { model.undo() }.disabled(model.taps.isEmpty)
        Button("Reload") { model.reload() }
        Button("Screens") { model.loadScreens(); showScreens = true }
        Toggle("Live", isOn: $model.live).toggleStyle(.checkbox)
      }
      .disabled(model.busy)
      Text(model.status).font(.caption).foregroundStyle(.secondary)
      Text(hover.map { "Pixel \($0.x), \($0.y)" } ?? " ").font(.caption.monospaced())
      Divider()
      Text("Taps").font(.subheadline)
      ScrollView {
        VStack(alignment: .leading) {
          ForEach(Array(model.taps.enumerated()), id: \.offset) { i, t in
            Text("\(i + 1). \(t.label)").font(.caption.monospaced())
          }
        }
        .frame(maxWidth: .infinity, alignment: .leading)
      }
      .frame(maxHeight: 90)
      Divider()
      promisesView
      if !model.problem.isEmpty {
        Divider()
        Text("Problem").font(.subheadline).foregroundStyle(.red)
        ScrollView {
          Text(model.problem).font(.caption2.monospaced()).textSelection(.enabled)
            .frame(maxWidth: .infinity, alignment: .leading)
        }
      }
      Spacer()
    }
  }
}

/// Every distinct screen the app can show; click one to go there.
struct ScreensView: View {
  @ObservedObject var model: Model
  @Binding var shown: Bool

  var body: some View {
    VStack(alignment: .leading) {
      HStack {
        Text(model.findingScreens ? "Finding every screen…" : "\(model.screens.count) screens")
          .font(.headline)
        Spacer()
        Button("Done") { shown = false }
      }
      ScrollView {
        LazyVGrid(columns: Array(repeating: GridItem(.fixed(110)), count: 8), spacing: 12) {
          ForEach(Array(model.screens.enumerated()), id: \.offset) { i, s in
            VStack(spacing: 2) {
              if let img = s.image {
                Image(decorative: img, scale: 1).resizable().interpolation(.none)
                  .frame(width: 96, height: 160).border(Color.gray)
              }
              Text("\(i + 1)").font(.caption2)
            }
            .onTapGesture {
              model.show(s, number: i + 1)
              shown = false
            }
          }
        }
      }
    }
    .padding()
    .frame(width: 960, height: 640)
  }
}
