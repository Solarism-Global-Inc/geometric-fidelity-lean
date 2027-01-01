# Reproducibility

Run every command from the folder containing this file.

## 1. Requirements

| Requirement | Notes |
|---|---|
| [elan](https://github.com/leanprover/elan) | Lean version manager. Reads `lean-toolchain` and installs Lean 4.37.1 automatically. |
| [Git](https://git-scm.com) | Fetches the pinned dependencies. |
| Python 3.8 or later | For the verification script and experiments. Standard library only. |
| Disk and network | About 12 GB free, and an internet connection for the first run. |
| Memory | Each Lean process can use about 9 GB, and up to six ran at once in our test. With less than 32 GB, see "Out of memory" in section 6. |

On Linux, macOS and Windows, elan's README gives the install command. Open a new terminal afterwards and
check that `lake --version` works. If Python is installed as `python3`, use that name below.

## 2. Get the dependencies

    lake exe cache get

This downloads Lean, clones the dependencies at the exact commits in `lake-manifest.json` and fetches
Mathlib's precompiled files. Do not run `lake update`, which would change the pinned versions.

## 3. Verify

    python verification/verify.py

The script makes three checks and exits with code 0 if all of them pass:

1. `[PASS] file hashes`: every file matches `SHA256SUMS.txt`.
2. `[PASS] build and axiom audit`: `lake build --wfail` succeeds, so there is no error, warning or
   `sorry`, and the audit accepts all 111 theorems.
3. `[PASS] theorem listing`: statements and axioms match `verification/theorem-listing.txt`.

The build log contains `axiom audit passed: 111 theorems`, and the last line is
`[PASS] theorem listing: written: 91, generated: 20, total: 111`.

The audit ([AxiomAudit.lean](lean/ScienceOfReality/AxiomAudit.lean)) is part of the build and fails if any
declaration uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

Without Python, `lake build --wfail` performs the second check. To repeat the build from scratch, delete
`.lake/build` first.

## 4. Experiments

    python experiments/experiments.py

This takes a few seconds and uses a fixed random seed. Compare the output with `experiments/results.txt`.
The very small rounding residuals (experiments 1, 5, 6 and 8) can differ between Python versions and
platforms. The experiments illustrate the theorems and are not part of any proof.

## 5. Exact versions

| Component | Version | Commit |
|---|---|---|
| Lean | 4.37.1 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Mathlib | v4.37.1 | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |

All other dependencies are pinned by commit in `lake-manifest.json`. The recorded runs used 64-bit
Windows 11, elan 4.5.0 and Python 3.12.10. Other platforms have not been tested.

## 6. If something fails

- **`lake` is not found:** open a new terminal, or add elan's `bin` folder to the `PATH`.
- **Mathlib starts compiling (this takes hours):** stop, run `lake exe cache get` again, then retry.
- **Out of memory (`failed to allocate`):** close other programs and build one file at a time by setting the
  environment variable `LEAN_NUM_THREADS` to `1`, then retry. PowerShell: `$env:LEAN_NUM_THREADS = "1"`.
  Linux and macOS: `export LEAN_NUM_THREADS=1`.
- **File hashes fail after a Git checkout:** line endings were converted. `.gitattributes` prevents this;
  re-clone, or use the released ZIP.
- **Path errors on Windows:** move the folder to a short path such as `C:\gf`.
