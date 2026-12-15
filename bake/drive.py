"""Drive a sprout app through the server: tap buttons by label, read the screen's text."""
import json, os, subprocess

SERVE = os.environ.get("SPROUT_SERVE", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".lake", "build", "bin", "serve"))


class Session:
    def __init__(self, app_dir):
        self.p = subprocess.Popen([SERVE, app_dir], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.errors = []

    def req(self, line):
        self.p.stdin.write(line + "\n")
        self.p.stdin.flush()
        reply = self.p.stdout.readline().rstrip("\n")
        if reply.startswith("error"):
            self.errors.append(f"{line}: {reply[6:]}")
        return reply

    def reset(self):
        return self.req("reset")

    def items(self):
        r = self.req("items")
        return json.loads(r[6:]) if r.startswith("items ") else []

    def texts(self):
        return [i["text"] for i in self.items() if i["kind"] == "text"]

    def buttons(self):
        return [i for i in self.items() if i["kind"] == "button"]

    def tap_label(self, label):
        for b in reversed(self.buttons()):
            if b["text"] == label:
                return self.req(f"tap {b['x'] + b['w'] // 2} {b['y'] + b['h'] // 2}")
        self.errors.append(f"no button labelled {label}")
        return None

    def screen(self):
        r = self.req("frame")
        if not r.startswith("frame "):
            return r
        _, w, h, px = r.split()
        w, h = int(w), int(h)
        sym = {"7": ".", "0": "#"}
        return "\n".join("".join(sym.get(c, c) for c in px[i * w:(i + 1) * w]) for i in range(h))

    def close(self):
        self.p.stdin.close()
        self.p.wait()
