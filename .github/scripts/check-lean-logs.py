#!/usr/bin/env python3
import re
import sys

mode = sys.argv[1]
log_path = sys.argv[2]

with open(log_path, encoding="utf-8", errors="replace") as f:
    lines = f.read().splitlines()

if mode == "sorry":
    bad = []
    for line in lines:
        if "declaration uses 'sorry'" in line or "declaration uses `sorry`" in line:
            if not re.search(r"(^|[ /])Challenge\.lean:", line):
                bad.append(line)
    if bad:
        print("ERROR: sorry found outside Challenge.lean:\n" + "\n".join(bad), file=sys.stderr)
        sys.exit(1)
    print("Zero sorry outside Challenge.lean verified.")
elif mode == "axioms":
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    count = 0
    for line in lines:
        if "does not depend on any axioms" in line:
            count += 1
        elif "depends on axioms:" in line:
            count += 1
            m = re.search(r"\[(.*)\]", line)
            if not m:
                print("ERROR: malformed axiom line:", line, file=sys.stderr)
                sys.exit(1)
            axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
            extra = axs - allowed
            if extra:
                print(f"ERROR: disallowed axioms {extra} in: {line}", file=sys.stderr)
                sys.exit(1)
    if count < 16:
        print(f"ERROR: expected 16 #print axioms outputs, saw {count}", file=sys.stderr)
        sys.exit(1)
    print(f"All {count} theorem axiom footprints verified within {sorted(allowed)}.")
else:
    raise ValueError(f"Unknown mode: {mode}")
