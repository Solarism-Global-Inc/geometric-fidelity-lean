# Geometric Fidelity: Lean library

Lean 4 library accompanying the paper

> **Geometric Fidelity: A Lean-Formalized Framework for Directed Transformations and Evolving Metrics**
> Lexx Lazerman · Kai.v0.1 · will.v0.1 · aim.v0.1

The framework has four objects: Information (a state), Will (a covector field), Fidelity (an operator
or metric) and Work (a line integral). The library develops an operator formulation and a metric
formulation, and proves when they agree and when they cannot. Its Lean name and namespace is
`ScienceOfReality`.

Every theorem is checked by Lean, with no `sorry` and no axioms beyond Lean's standard three. The library
has not been peer reviewed, and **novelty of the results has not been established**; related work is listed
in [docs/MATHEMATICS.md](docs/MATHEMATICS.md#9-related-work).

## Main results

| Result | Lean theorem |
|---|---|
| **Convergence.** For a given Will, every positive operator system has a metric with the same histories. | `pathA_is_pathB` |
| **Separation.** One metric serves every Will iff the operator is symmetric and positive. | `universal_metric_iff` |
| **Stillness.** A system driven by one potential, with positive Fidelity, returns to an earlier state only if it never moved. | `stillness` |
| **Motion does not determine Work.** Two systems share one closed history with Work `0` and `2π`. | `same_history_different_work` |
| **Duality.** A nonlinear learning law for the operator is linear for its inverse metric. | `metric_learning_linear` |

Results hold on a vector space (one chart), and some assume finite dimension. In the source, *Path A* is
the operator formulation, *Path B* the metric formulation and *Path C* the correspondence between them.

## Contents

| Path | Contents |
|---|---|
| `lean/` | Complete Lean source |
| `docs/MATHEMATICS.md` | Definitions, theorems, readable proofs, related work, open problems |
| `docs/THEOREM-INDEX.md` | All theorems by category, with statements |
| `REPRODUCIBILITY.md` | How to rebuild and check everything |
| `verification/` | Verification script, theorem listing with axioms, recorded build log |
| `experiments/` | Numerical illustrations and recorded output |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned versions |
| `LICENSE`, `NOTICE`, `CITATION.cff` | License, credits, citation metadata |
| `SHA256SUMS.txt` | SHA-256 of every other file |

The source contains 91 theorems: 30 primary, 55 supporting, 4 witnesses and 2 toolchain tests. The axiom
audit reports 111 because Lean generates 20 more from definitions and structures.

## Quick check

With [elan](https://github.com/leanprover/elan), Git and Python 3.8+ installed, run from this folder:

    lake exe cache get
    python verification/verify.py

See [REPRODUCIBILITY.md](REPRODUCIBILITY.md) for details and expected output.

## Credits

| Contributor | Designation |
|---|---|
| Lexx Lazerman | Human author |
| Kai.v0.1 | AI collaborator |
| will.v0.1 | Collaborative identity |
| aim.v0.1 | Collaborative identity |

Lexx Lazerman is responsible for this work. AI assistance was used in the mathematical exploration, Lean
implementation and documentation. Every proof is checked by Lean, independently of how it was written.

## License

Copyright 2026 Lexx Lazerman. Licensed under the [Apache License 2.0](LICENSE), the license used by Lean
and Mathlib.
