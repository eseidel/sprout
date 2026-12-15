#!/usr/bin/env python3
"""Hidden acceptance checks for the three bake-off tasks. Usage: accept.py APP_DIR"""
import sys
from drive import Session

def has(texts, *parts):
    joined = " ".join(texts)
    return all(p in joined for p in parts)

def run(app):
    results = {}
    def check(name, ok):
        results[name] = bool(ok)
    s = Session(app); s.reset()
    check("launch: $1,234 and PAY", has(s.texts(), "$1,234") and any(b["text"] == "PAY" for b in s.buttons()))
    check("launch: no LAST, no UNDO", not has(s.texts(), "LAST") and not any(b["text"] == "UNDO" for b in s.buttons()))
    # Task 2: amount
    s.tap_label("PAY")
    check("amount starts at $25?", has(s.texts(), "$25?"))
    s.tap_label("+"); s.tap_label("+")
    check("+ twice shows $35?", has(s.texts(), "$35?"))
    s.tap_label("OK")
    check("pays $35: $1,199", has(s.texts(), "$1,199"))
    # Task 3: last payment and undo
    t = s.texts()
    check("shows LAST $35", has(t, "LAST") and has(t, "$35"))
    check("UNDO shown after payment", any(b["text"] == "UNDO" for b in s.buttons()))
    s.tap_label("UNDO")
    check("UNDO refunds: $1,234", has(s.texts(), "$1,234"))
    check("after UNDO: no LAST, no UNDO", not has(s.texts(), "LAST") and not any(b["text"] == "UNDO" for b in s.buttons()))
    # Task 2: clamping and reset
    s.tap_label("PAY")
    for _ in range(10): s.tap_label("-")
    check("- clamps at $5?", has(s.texts(), "$5?"))
    for _ in range(30): s.tap_label("+")
    check("+ clamps at $100?", has(s.texts(), "$100?"))
    s.tap_label("CANCEL")
    check("CANCEL keeps $1,234", has(s.texts(), "$1,234"))
    s.tap_label("PAY")
    check("amount resets to $25? on reopening", has(s.texts(), "$25?"))
    s.tap_label("CANCEL")
    # Task 1: no overdraft. 12 x $100 = 1200 -> $34; then $25 -> $9.
    for _ in range(12):
        s.tap_label("PAY")
        for _ in range(15): s.tap_label("+")
        s.tap_label("OK")
    check("12 x $100 leaves $34", has(s.texts(), "$34"))
    s.tap_label("PAY"); s.tap_label("OK")
    check("$25 leaves $9", has(s.texts(), "$9"))
    s.tap_label("PAY"); s.tap_label("OK")
    check("overdraft: NO FUNDS shown", has(s.texts(), "NO FUNDS"))
    s.tap_label("CANCEL")
    check("overdraft: balance stays $9", has(s.texts(), "$9") and not has(s.texts(), "-"))
    check("UNDO still undoes only the last ($25): $34", (s.tap_label("UNDO"), has(s.texts(), "$34"))[1])
    results["runtime errors"] = len([e for e in s.errors if not e.startswith("no button")])
    s.close()
    return results

if __name__ == "__main__":
    r = run(sys.argv[1])
    passed = sum(1 for k, v in r.items() if k != "runtime errors" and v)
    total = len(r) - 1
    for k, v in r.items():
        print(f"{'PASS' if v is True else 'FAIL' if v is False else v}  {k}")
    print(f"{passed}/{total} passed")
