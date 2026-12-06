#!/usr/bin/env python3
import json
import os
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
    repo_root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    with open(os.path.join(repo_root, "comparator.json"), encoding="utf-8") as cf:
        expected = list(json.load(cf)["theorem_names"])
    seen = []
    for line in lines:
        m_no = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        m_ax = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line.strip())
        if m_no:
            seen.append(m_no.group(1))
        elif m_ax:
            thm = m_ax.group(1)
            axs = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
            extra = axs - allowed
            if extra:
                print(f"ERROR: disallowed axioms {extra} in: {line}", file=sys.stderr)
                sys.exit(1)
            seen.append(thm)
    if len(seen) != len(set(seen)):
        print(f"ERROR: duplicate theorem axiom reports in: {seen}", file=sys.stderr)
        sys.exit(1)
    if set(seen) != set(expected):
        missing = sorted(set(expected) - set(seen))
        unexpected = sorted(set(seen) - set(expected))
        print(
            f"ERROR: theorem set mismatch; missing={missing}, unexpected={unexpected}",
            file=sys.stderr,
        )
        sys.exit(1)
    print(f"All {len(seen)} expected theorem axiom footprints verified within {sorted(allowed)}.")
else:
    raise ValueError(f"Unknown mode: {mode}")
