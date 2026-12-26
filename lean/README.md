<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | an independent proof checker agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_riesz-energy-homogeneous-manifolds/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds).

Theorem numbers as in version 2 of the paper.

This folder proves Theorem 1.1, Theorem 1.2, and Corollary 1.3 (parts 1, 2, and 3) of the paper — five compared theorems in Lean. Three supporting facts on the setting of Section 1.1 (analytic continuation, Poisson summation, and derivative at zero of the Epstein zeta function; existence of the Leech lattice; and the unit sphere example) are also proved without external hypotheses in the library (`SphericalCrystallization/MainTheorems.lean`).

- **No step of the paper is assumed. Theorem 1.1 (every dimension $d \ge 2$ and every covolume-1 lattice $\Gamma$) and all $d = 2$ results in Theorem 1.2 and Corollary 1.3 use no external theorem hypotheses.**
- Two published results of others are passed as explicit theorem inputs (not formalized in Lean, and not custom Lean axioms) for $d = 8$ and $d = 24$ only: `GaussianUniversalOptimality` (Cohn, Kumar, Miller, Radchenko, and Viazovska, Ann. of Math. 196 (2022), Theorem 1.4 — used in Theorem 1.2 and Corollary 1.3 (1) and (2)) and `GaussianPeriodicUniqueness` (the same paper, Corollary 1.5 — used only in Corollary 1.3 (2)). For $d = 2$, Gaussian universal optimality of the triangular lattice among periodic configurations of density 1 is proved without external hypotheses inside this library.
- All proofs use only Lean's three standard axioms.
- Not formalized: that a shortest path is unique below the injectivity radius (so the inverse exponential map is any choice of initial velocities of constant-speed shortest paths), that the singularity of the Epstein zeta function at $s = d$ is a simple pole or its residue, the numerical plots in Figure 2(b)–(c), and the open questions and remarks of Section 7.
- The one file with open proofs is `RegistryChallenge.lean`. It states the five compared theorems for an independent check with `lake comparator`.
- The files in `SphericalCrystallization/External` are by other authors: three from [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and the 225 files in `SphericalCrystallization/External/Triangular` from [openai/math](https://github.com/openai/math). `../NOTICE` has the details.

Footnote 2 of the frozen version 2 manuscript describes an earlier Lean development at tag `v1.12`; this folder supersedes it with the five compared theorems (plus three supporting setting theorems proved in the library) listed in [WHAT_TO_READ.md](WHAT_TO_READ.md) and `CLAIM_MAP.tsv`.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` has one line on the scope of each statement.

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. The comparator checks that the library proves exactly the statements of `RegistryChallenge.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
