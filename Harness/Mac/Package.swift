// swift-tools-version:5.9
import PackageDescription

let package = Package(
  name: "Harness",
  platforms: [.macOS(.v14)],
  targets: [.executableTarget(name: "Harness", path: "Sources/Harness")]
)
