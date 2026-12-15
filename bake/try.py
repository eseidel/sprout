#!/usr/bin/env python3
"""Try the app: run steps from launch and show what's on screen after each.

    python3 try.py [STEP ...] [--screen]

Steps: `tap LABEL` (tap the button with that label), `tap X Y` (tap a pixel), `state`
(print the app's state). With --screen, prints the final screen as pixels (. is white,
# black, digits are other colors: 1 blue, 2 green, 3 cyan, 4 red, 5 magenta, 6 yellow).
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from drive import Session

here = os.path.dirname(os.path.abspath(__file__))
args = [a for a in sys.argv[1:] if a != "--screen"]
s = Session(os.path.join(here, "app"))
out = []
def show(label):
    items = s.items()
    texts = [i["text"] for i in items if i["kind"] == "text"]
    buttons = [i["text"] for i in items if i["kind"] == "button"]
    out.append(f"{label}\n  text: {texts}\n  buttons: {buttons}")
r = s.reset()
if r.startswith("error"):
    out.append(f"ERROR at launch: {r[6:]}")
else:
    show("launch")
    for step in args:
        parts = step.split()
        if parts[:1] == ["state"]:
            out.append("state: " + s.req("state")[6:])
            continue
        if len(parts) == 3 and parts[0] == "tap" and parts[1].lstrip("-").isdigit():
            r = s.req(f"tap {parts[1]} {parts[2]}")
        elif parts[:1] == ["tap"]:
            before = len(s.errors)
            r = s.tap_label(" ".join(parts[1:]))
            if len(s.errors) > before and r is None:
                out.append(f"ERROR: {s.errors[-1]}")
                continue
        else:
            out.append(f"unknown step: {step}")
            continue
        if r and r.startswith("error"):
            out.append(f"ERROR after '{step}': {r[6:]}")
        else:
            show(f"after '{step}'")
    if "--screen" in sys.argv:
        out.append(s.screen())
s.close()
print("\n".join(out))
with open(os.path.join(here, "try.log"), "a") as f:
    errs = sum(1 for line in out if line.startswith("ERROR"))
    f.write(f"{time.time():.0f} steps={len(args)} errors={errs} {' | '.join(l for l in out if l.startswith('ERROR'))}\n")
