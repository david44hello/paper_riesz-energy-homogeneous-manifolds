# Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/UESTK.LMYMW  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25542462  
**Preprint (Hexagon):** [hexagon:2612.02884](https://hexagonmath.org/2612.02884)  
**Archive (Zenodo, all versions):** [doi:10.5281/zenodo.25290783](https://doi.org/10.5281/zenodo.25290783)

This repository contains the frozen manuscript (`v2`), public LaTeX source, figures, and shared Lean 4 / Mathlib formalization (`lean/`) for *Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24*.

**Companion paper:** *Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks*, [`david44hello/paper_spherical-crystallization`](https://github.com/david44hello/paper_spherical-crystallization), Hexagon [2612.02883](https://hexagonmath.org/2612.02883), Zenodo [doi:10.5281/zenodo.25290764](https://doi.org/10.5281/zenodo.25290764). Both repositories carry the same byte-identical shared `lean/` formalization.

## Summary

Let `M ⊂ R^m` be a compact smooth `d`-dimensional extrinsically homogeneous submanifold of volume `A`, such as a round sphere or a flat torus. For `-2 < s < d`, the optimal Riesz `s`-energy of `N` points on `M` has leading term `I_s(M) N^2` and next term of order `N^{1+s/d}`:

- **Theorem 1.1** (`thm:upper`): For every dimension `d >= 2` and every covolume-one lattice `Γ ⊂ R^d`, randomly shifted lattices from totally real number fields with polylogarithmic box discrepancy (Lemmas 3.1–3.2) yield configurations matching the Epstein zeta upper bound `A^{-s/d} Z_Γ(s)` for `0 < s < d`, the opposite lower bound for `-2 < s < 0` (where energy is maximized), and `(1/d) log A + Z'_Γ(0)` for the logarithmic energy.
- **Theorem 1.2** (`thm:exact`): In dimensions `d ∈ {2, 8, 24}`, combining Theorem 1.1 with the opposite lower bound from universal optimality of `A_2`, `E_8`, and the Leech lattice `Λ_24` (proved in the companion paper) determines the exact second-order Riesz (`-2 < s < d`, `s ≠ 0`) and logarithmic energy constants on every compact smooth extrinsically homogeneous `d`-manifold `M` (generalizing the Brauchart–Hardin–Saff conjecture beyond spheres).
- **Corollary 1.3** (`cor:cryst`): Consequently, nearly optimal subcritical Riesz and logarithmic energy configurations on every such `M` are uniformly distributed, crystallize locally to `A_2`, `E_8`, or `Λ_24` around all but `o(N)` points, and satisfy Gruber's hexagonal pattern when `d = 2`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/riesz_energy_homogeneous_manifolds_v2.pdf` | Frozen `v2` manuscript PDF (18 pages) |
| `paper/riesz_energy_homogeneous_manifolds_v2.tex` | Public LaTeX source for `v2` (with `paper/fig1_landscape_B_v2.pdf` and `paper/fig1_tiling_B_v2.pdf`) |
| `lean/` | Shared pure-Mathlib Lean 4 (`v4.35.0`, `module` mode) formalization (10 frozen comparator targets `T01`–`T10` + non-vacuity witnesses `NV`, checked with `lake comparator` using `nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, metadata, and frozen Lean statement files |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds/tree/v1.12/lean (checked with `lake comparator` using `nanoda` 0.4.32). 2 of 10 checked statements are proved unconditionally (Lemmas 3.1 and 3.2, and Proposition 1.5 of the companion paper, which shares this Lean code), and 8 (including Theorem 1.2, Corollary 1.3, and Lemma 2.1, with Theorem 1.1 as an internal step) are proved from the geometric estimates for the manifold in Sections 2, 4, and 5 of the companion paper, proved there by hand, and in part from the Gaussian universal optimality and periodic uniqueness theorems and the defining properties of the Leech lattice, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Theorem 1.2, Corollary 1.3, and Lemma 2.1 are not formalized as stated.

Statement by statement:

| Statement in this paper | Lean Target / Declaration | Status |
| --- | --- | --- |
| Theorem 1.1 (`thm:upper`, eqs. (1.4)–(1.6)) | Internal kernel-checked lemmas `optRiesz_upper_subcrit`, `optRiesz_lower_neg`, `optLog_upper` in `T06_SubcriticalLog.lean` | `PROVED GIVEN` (`HomogeneousManifold` data only; zero `GaussianUniversalOptimality`) |
| Theorem 1.2 (`thm:exact`, eqs. (1.7)–(1.8)) | `T06` (`t06_double_box_ibp_and_subcritical_log_asymptotics`) | `PROVED GIVEN` (`HomogeneousManifold` data + `GaussianUniversalOptimality`) |
| Corollary 1.3(1) (uniform distribution) | `T07` part 1 (`t07_macroscopic_equidistribution_and_even_lattice_rigidity`) | `PROVED GIVEN` (`HomogeneousManifold` data + `GaussianUniversalOptimality`) |
| Corollary 1.3(2) (local crystallization) | `T08` (`t08_universal_local_lattice_crystallization`) | `PROVED GIVEN` (`HomogeneousManifold` data + `GaussianUniversalOptimality` + `GaussianPeriodicUniqueness` in `d ∈ {8, 24}` only) |
| Corollary 1.3(3) (Gruber hexagonal pattern, `d = 2`) | `T09` part 1 (`t09_gruber_hexagonal_conjecture_and_stolarsky_discrepancy`) | `PROVED GIVEN` (`HomogeneousManifold 2 m` data + `GaussianUniversalOptimality triangularLattice`) |
| Lemma 2.1 (configuration Mellin identities) | `T02` (`t02_exact_mellin_identities_and_pole_cancellation`) | `PROVED GIVEN` (`HomogeneousManifold` data for continuous terms; lattice parts unconditional) |
| Lemmas 3.1–3.2 (dual norm floor & box discrepancy) | `T05` (`t05_dual_lattice_floor_and_box_discrepancy`) | `PROVED` (unconditional; zero external hypotheses) |
| Lemmas 4.1, 5.1, 5.2 (random tiling, low/high frequencies, curved cubes) | `T06` helper modules (`T06_RandomTiling.lean`, `T06_FlatCubeModel.lean`, `T06_FlatCubeBounds.lean`, `T06_FlatCubeAsymptotics.lean`, `T06_LargeTLimit.lean`, `T06_SubcriticalLog.lean`) | `PROVED GIVEN` (`HomogeneousManifold` data; 1D IBP unconditional) |
| Non-vacuity witnesses (`A_2`, `E_8`, Clifford torus `T^2`) | `NV` (`nv_lattice_and_manifold_witnesses`) | `PROVED` (unconditional) |

## How to Verify

```bash
cd lean
./scripts/check.sh
```

See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for full architecture, scope details, and `lake comparator` (`nanoda 0.4.32`) verification instructions.

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization, comparator configuration, and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`lean/LICENSE`](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:50:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
