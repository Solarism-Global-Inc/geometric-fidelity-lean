"""Verify this package. Run from anywhere: python verification/verify.py

1. Checks every file against SHA256SUMS.txt.
2. Builds the library with `lake build --wfail`: any error, warning or `sorry` fails. The build
   includes AxiomAudit.lean, which rejects every axiom except propext, Classical.choice, Quot.sound.
3. Regenerates the theorem listing and compares it with verification/theorem-listing.txt.

Needs Python 3.8+ and `lake` on the PATH. Run `lake exe cache get` once beforehand.
"""
import hashlib
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ok = True
sys.stdout.reconfigure(encoding="utf-8", errors="replace")


def report(name, good, detail=""):
    global ok
    ok = ok and good
    print(f"[{'PASS' if good else 'FAIL'}] {name}{': ' + detail if detail else ''}", flush=True)


def run(*cmd):
    r = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return r.returncode, r.stdout.decode("utf-8", "replace").replace("\r\n", "\n")


lines = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").split("\n")
entries = [line.split("  ", 1) for line in lines if line]
bad = [n for h, n in entries
       if not (ROOT / n).is_file() or hashlib.sha256((ROOT / n).read_bytes()).hexdigest() != h]
report("file hashes", not bad, f"{len(entries)} files" if not bad else "changed or missing: " + ", ".join(bad))

code, out = run("lake", "build", "--wfail")
print("\n".join(s for s in out.split("\n") if s.strip() and not s.startswith("trace")))
report("build and axiom audit", code == 0 and "axiom audit passed: 111 theorems" in out)

code, out = run("lake", "env", "lean", "verification/ListTheorems.lean")
same = code == 0 and out == (ROOT / "verification/theorem-listing.txt").read_text(encoding="utf-8")
report("theorem listing", same, out.strip().split("\n")[-1])

sys.exit(0 if ok else 1)
