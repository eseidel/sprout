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
  var scale: CGFloat { (model.frame?.height ?? 80) > 100 ? 4 : 6 }

  var body: some View {
    HStack(alignment: .top, spacing: 16) {
      screen
      sidebar.frame(width: 360)
    }
    .padding(16)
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
      ForEach(model.promises) { p in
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
      }
      .disabled(model.busy)
      Text(model.status).font(.caption).foregroundStyle(.secondary)
      Text(hover.map { "Pixel \($0.x), \($0.y)" } ?? " ").font(.caption.monospaced())
      Divider()
      Text("Taps").font(.subheadline)
      ScrollView {
        VStack(alignment: .leading) {
          ForEach(Array(model.taps.enumerated()), id: \.offset) { i, t in
            Text("\(i + 1). \(t.x), \(t.y)").font(.caption.monospaced())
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
