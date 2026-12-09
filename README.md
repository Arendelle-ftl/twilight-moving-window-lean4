# Threshold amplitudes and twilight times for half-line tunnelling: Lean 4 formalization

This repository contains the Lean 4 formalization that accompanies the article

> Tinglong Feng, *Threshold amplitudes and twilight times for half-line tunnelling*.

The article is distributed separately and is not part of this repository. Its numbered statements and its index of formal results are recorded here as data, so that every result can be traced to a compiled declaration.

## Status

- The project uses Lean 4.36.0 (`lean-toolchain`) and mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json`).
- It has 397 source modules in three libraries, `Twilight/`, `TwilightExtensions/` and `ABCFormal/`. The default Lake target builds them all.
- The build prints no errors and no warnings.
- The axiom audit covers 5,805 safe declarations, including private and generated ones. Their transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. Lean classifies six further project declarations as unsafe or partial, and the audit excludes them.
- The article has 50 numbered statements. Its index has 333 entries, and the statement map has 306 endpoint references.

The workflow **Lean 4.36 verification** (`.github/workflows/verify.yml`) rebuilds the three libraries from source on a fresh runner and repeats all these checks. It runs on every push, and it can be started by hand from the Actions tab with *Run workflow*. A run takes about half an hour.

## What the results cover

| Sections | Result |
| --- | --- |
| 1–3 | The Dirichlet Hamiltonian, its Sobolev domain and the bottom of its spectrum, its unitary group and Green kernel, the nonvanishing criterion for a regular square-root threshold, and the necessary and sufficient logarithmic amplitude-ratio condition for a late crossing with coefficient ten. The threshold theorem states its tail-integrability hypothesis explicitly. |
| 4–5 | Starting from a finite nonnegative barrier profile with positive integral on every subinterval, the construction produces the first resonance and a capped ground branch. For the normalized boxed mode and capped ground state in the same opened potential, the exact evolution in the well has an amplitude error that is uniformly little-o of the threshold envelope on the full interval `8 S ≤ Γ t ≤ 12 S`. The probability error divided by the squared norm of the leading vector sum tends to zero uniformly on this interval. |
| 6 | The square barrier has a width and an amplitude-ratio prefactor calculated separately. Both preparations satisfy the full moving-window theorem. The comparison with the earlier Lambert-W estimate keeps the barrier-height dependence of the threshold weight. |
| 7 | For a fixed exterior offset, the true continuum threshold is the exterior potential. The boxed and capped survival amplitudes have a full-energy, fixed-height time asymptotic. Their pole and threshold envelopes give the late-crossing coefficient in the high-barrier limit. |
| 8 | A displaced Pöschl–Teller barrier has a pole and a normalized capped ground state for the same barrier family. The full-energy survival amplitude is the matrix element of the exact unitary group. For the spatial observable the well ends at the left classical turning point, and the fixed-height time limit in the article uses a triangular energy window. The two observables each have a late envelope-crossing law. |
| 9 | For fixed diagonal box occupations with positive ground weight and finite sixth moment, the mean number in the well has a fixed-height tail. The pole and threshold approximation gives uniform weighted wave and number errors on the twilight window. The late crossing shifts by −log(W/w₁), for both a filled box and a thermal Fermi gas. |

## Finding a result

1. `verification/statement-map.tsv` lists each numbered statement of the article with the declarations that state it, written as `Module/declaration`. The module is a file of `ABCFormal/`.
2. `verification/statement-types.txt` gives the compiled Lean type of each of these declarations, with all of its hypotheses. `StatementAudit.lean` generates this file, and the workflow fails if the committed copy differs from the generated one.
3. `verification/article-index.tsv` is the index of formal results of the article. A reference `[L n]` in the article is entry `L n` of this table.

Some numbered statements combine several declarations, for example an analytic identity, an operator realization and a limit. The map lists them together. Whether a declaration says what the article says is a matter of reading its type and the definitions it uses; the audits check that the declarations exist, are unique and depend only on the three standard axioms.

## Reproducing the checks

Install [elan](https://github.com/leanprover/elan). It reads the Lean version from `lean-toolchain`. Then run these commands from the project root.

```sh
lake exe cache get
lake build
lake env lean FullPaperAudit.lean
lake env lean StatementAudit.lean
python3 scripts/verify_statement_map.py
lake env lean ABCAudit.lean
lake env lean MovingAudit.lean
lake env lean verification/SquareWindow.lean
```

- `lake exe cache get` downloads the compiled mathlib files, and `lake build` compiles the 397 project modules.
- `FullPaperAudit.lean` requires every source file of the three libraries to be imported by their root modules. For every safe declaration of these modules it collects the transitive axioms and fails on anything other than `propext`, `Classical.choice` and `Quot.sound`. A proof admitted through `sorryAx` fails this check.
- `StatementAudit.lean` requires every index entry and every endpoint of the statement map to match exactly one safe declaration of the listed module, and writes `verification/statement-types.txt`.
- `scripts/verify_statement_map.py` checks the numbering of the statement map and that each of its endpoints is an index entry.
- `ABCAudit.lean` and `MovingAudit.lean` repeat the axiom audit for the `ABCFormal` library and for its moving-window modules, and print the axioms of selected theorems. `verification/SquareWindow.lean` specializes the moving-window theorem to the square barrier.

Two further tools are not part of the workflow. `lake env lean Inventory.lean` prints the names of all safe declarations of `ABCFormal`. `lake env lean scripts/DepGraph.lean` followed by `python3 scripts/unused_declarations.py` reports source declarations that no entry of `scripts/endpoints.txt` depends on.

## AI use

Claude Fable 5.2 (Anthropic) and ChatGPT Astra 6.2 (OpenAI) were used to construct and compile the Lean 4 code.

## License

Copyright 2026 Tinglong Feng.

Released under the Apache License, Version 2.0. See `LICENSE`.
