import Foundation

/// The Lean app server (`serve APP_DIR`), driven one line at a time over pipes.
final class Server {
  private let process = Process()
  private let input = Pipe()
  private let output = Pipe()
  private var buffer = Data()

  init(binary: URL, args: [String], cwd: URL) throws {
    process.executableURL = binary
    process.arguments = args
    process.currentDirectoryURL = cwd
    process.standardInput = input
    process.standardOutput = output
    process.standardError = FileHandle.standardError
    try process.run()
  }

  /// Send one request and wait for its one-line reply.
  func request(_ line: String) throws -> String {
    input.fileHandleForWriting.write((line + "\n").data(using: .utf8)!)
    while true {
      if let nl = buffer.firstIndex(of: UInt8(ascii: "\n")) {
        let reply = String(decoding: buffer[buffer.startIndex..<nl], as: UTF8.self)
        buffer.removeSubrange(buffer.startIndex...nl)
        return reply
      }
      let data = output.fileHandleForReading.availableData
      if data.isEmpty { throw HarnessError.message("the app server exited") }
      buffer.append(data)
    }
  }

  func stop() {
    try? input.fileHandleForWriting.close()
    if process.isRunning { process.terminate() }
  }
}

enum HarnessError: Error, CustomStringConvertible {
  case message(String)
  var description: String {
    switch self { case .message(let m): return m }
  }
}

/// Run a command to completion, returning its exit status and combined output.
func run(_ args: [String], cwd: URL) -> (Int32, String) {
  let p = Process()
  p.executableURL = URL(fileURLWithPath: "/usr/bin/env")
  p.arguments = args
  p.currentDirectoryURL = cwd
  let pipe = Pipe()
  p.standardOutput = pipe
  p.standardError = pipe
  do { try p.run() } catch { return (-1, "\(error)") }
  let data = pipe.fileHandleForReading.readDataToEndOfFile()
  p.waitUntilExit()
  return (p.terminationStatus, String(decoding: data, as: UTF8.self))
}
