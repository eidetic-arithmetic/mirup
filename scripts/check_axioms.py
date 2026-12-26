"""Check a Lean audit log against Audit.lean and the recorded receipt AXIOM-AUDIT.txt.

Allowed axioms: propext, Classical.choice, Quot.sound, and native_decide axioms of the
data-acceptance theorems (names ending in `._native.native_decide.ax_<i>_<j>`)."""

import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = re.compile(r"^Mirup\.[\w.]*_accepted\._native\.native_decide\.ax_\d+_\d+$")


def read_audit(path):
    text = path.read_text(encoding="utf-8")
    text = re.sub(r",\n\s+", ", ", text)  # join wrapped axiom lists
    entries = {}
    for line in text.splitlines():
        m = re.fullmatch(r"'(.+)' depends on axioms: \[(.*)\]", line)
        if m:
            name, found = m.groups()
            axioms = {x.strip() for x in found.split(",") if x.strip()}
        else:
            m = re.fullmatch(r"'(.+)' does not depend on any axioms", line)
            if not m:
                continue
            name, axioms = m[1], set()
        bad = {a for a in axioms - STANDARD if not NATIVE.match(a)}
        if bad:
            raise ValueError(f"{name}: unexpected axioms {sorted(bad)}")
        entries[name] = axioms
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit", type=Path)
    args = parser.parse_args()
    expected = set(re.findall(r"^#print axioms (\S+)\s*$",
                              (ROOT / "formal/Audit.lean").read_text(encoding="utf-8"), re.M))
    recorded = read_audit(ROOT / "formal/AXIOM-AUDIT.txt")
    actual = read_audit(args.audit)
    for label, entries in [("recorded", recorded), ("actual", actual)]:
        if entries.keys() != expected:
            raise ValueError(f"{label}: missing {sorted(expected - entries.keys())}, "
                             f"extra {sorted(entries.keys() - expected)}")
    if actual != recorded:
        raise ValueError(f"dependencies differ: {sorted(n for n in expected if actual[n] != recorded[n])}")
    print(f"Checked {len(actual)} declarations; all dependency sets match the receipt.")


if __name__ == "__main__":
    main()
