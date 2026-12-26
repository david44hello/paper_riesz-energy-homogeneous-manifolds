# Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/UESTK.LMYMW  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25646307  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25290783  
**Hexagon Math:** https://hexagonmath.org/2612.02884

## Abstract

Let M be a compact smooth d-dimensional submanifold of Euclidean space whose Euclidean symmetries act transitively on it, such as a round sphere or a flat torus. When −2 < s < d, the optimal Riesz s-energy of N points on M has leading term I_s(M) N² and next term of order N^{1+s/d}. Given any d ≥ 2 and any covolume-one lattice Γ ⊂ ℝ^d, we use randomly shifted lattices from totally real number fields to build configurations whose energy is at most I_s(M) N² + A^{−s/d} Z_Γ(s) N^{1+s/d} + o(N^{1+s/d}) for 0 < s < d, where A is the volume of M and Z_Γ is the Epstein zeta function. We prove analogous bounds for −2 < s < 0, where we maximize the energy, and for the logarithmic energy. In dimensions 2, 8 and 24, these bounds meet the opposite bounds from universal optimality of A₂, E₈ and the Leech lattice. Thus we determine the second-order term on every such M, as Brauchart, Hardin and Saff conjectured for spheres, and we conclude that nearly optimal configurations crystallize.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds/tree/main/lean (all 5 compared main theorems and corollaries are checked with lake comparator and nanoda 0.4.32). Using Lean's three standard axioms (with no custom axioms, no native_decide, and no own steps of this paper assumed), 2 of the 5 compared statements—Theorem 1.1 (SphericalCrystallization.theorem_1_1_upper_bounds) and Corollary 1.3(3) (SphericalCrystallization.corollary_1_3_hexagonal, d = 2)—are proved unconditionally (together with three additional Section 1.1 setting facts in MainTheorems.lean), and the remaining 3—Theorem 1.2 (SphericalCrystallization.theorem_1_2_exact_second_order), Corollary 1.3(1) (SphericalCrystallization.corollary_1_3_uniform_distribution), and Corollary 1.3(2) (SphericalCrystallization.corollary_1_3_local_crystallization)—are proved unconditionally for d = 2 (using bundled Apache-2.0 triangular-lattice modules attributed in NOTICE) and for d in {8, 24} from the published Cohn–Kumar–Miller–Radchenko–Viazovska (Ann. of Math. 196, 2022, Theorem 1.4 and Corollary 1.5) universal-optimality and periodic-uniqueness hypotheses GaussianUniversalOptimality and GaussianPeriodicUniqueness passed as theorem inputs (not formalized in Lean). Not formalized: uniqueness of shortest paths below injectivity radius, the simple-pole residue of Epstein zeta at s = d, Figure 2(b)–(c) numerical experiments, and Section 7 open questions and remarks.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_riesz-energy-homogeneous-manifolds/

## Contents

- `paper/riesz_energy_homogeneous_manifolds_v3.pdf`: the paper (v3, 18 pages).
- `paper/riesz_energy_homogeneous_manifolds_v3.tex`: its LaTeX source.
- `paper/fig1_landscape_B_v2.pdf, paper/fig1_tiling_B_v2.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:50:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 05:10:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981647** (`2026-12-26 05:12:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
