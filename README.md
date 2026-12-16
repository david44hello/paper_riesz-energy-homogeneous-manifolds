# Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.12` (December 16, 2026)  
**Preprint (Hexagon):** [hexagon:2612.02884](https://hexagonmath.org/2612.02884)  
**Archive (Zenodo, all versions):** [doi:10.5281/zenodo.25290783](https://doi.org/10.5281/zenodo.25290783)

This repository contains the frozen manuscript (`v1.12`), public LaTeX source, figures, and shared Lean 4 / Mathlib formalization (`lean/`) for *Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24*.

**Companion paper:** *Gruber's Hexagonal Conjecture Holds on Spheres and Fails on Disks* (`v1.17`), [`david44hello/paper_spherical-crystallization`](https://github.com/david44hello/paper_spherical-crystallization), Hexagon [2612.02883](https://hexagonmath.org/2612.02883), Zenodo [doi:10.5281/zenodo.25290764](https://doi.org/10.5281/zenodo.25290764). Both repositories carry the same byte-identical shared `lean/` formalization.

## Summary

Let `M ⊂ R^m` be a compact smooth `d`-dimensional extrinsically homogeneous submanifold of volume `A`, such as a round sphere or a flat torus. For `-2 < s < d`, the optimal Riesz `s`-energy of `N` points on `M` has leading term `I_s(M) N^2` and next term of order `N^{1+s/d}`:

- **Theorem 1.1** (`thm:upper`): For every dimension `d >= 2` and every covolume-one lattice `Γ ⊂ R^d`, randomly shifted lattices from totally real number fields with polylogarithmic box discrepancy (Lemmas 3.1–3.2) yield configurations matching the Epstein zeta upper bound `A^{-s/d} Z_Γ(s)` for `0 < s < d`, the opposite lower bound for `-2 < s < 0` (where energy is maximized), and `(1/d) log A + Z'_Γ(0)` for the logarithmic energy.
- **Theorem 1.2** (`thm:exact`): In dimensions `d ∈ {2, 8, 24}`, combining Theorem 1.1 with the opposite lower bound from universal optimality of `A_2`, `E_8`, and the Leech lattice `Λ_24` (proved in the companion paper) determines the exact second-order Riesz (`-2 < s < d`, `s ≠ 0`) and logarithmic energy constants on every compact smooth extrinsically homogeneous `d`-manifold `M` (generalizing the Brauchart–Hardin–Saff conjecture beyond spheres).
- **Corollary 1.3** (`cor:cryst`): Consequently, nearly optimal subcritical Riesz and logarithmic energy configurations on every such `M` are uniformly distributed, crystallize locally to `A_2`, `E_8`, or `Λ_24` around all but `o(N)` points, and satisfy Gruber's hexagonal pattern when `d = 2`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/goel_161B_homogeneous_energies_v1.12.pdf` | Frozen `v1.12` manuscript PDF (18 pages) |
| `paper/goel_161B_homogeneous_energies_v1.12.tex` | Public LaTeX source for `v1.12` (with `paper/fig1_landscape_B_v2.pdf` and `paper/fig1_tiling_B_v2.pdf`) |
| `lean/` | Shared pure-Mathlib Lean 4 (`v4.35.0`, `module` mode) formalization (10 frozen comparator targets `T01`–`T10` + non-vacuity witnesses `NV`, checked with `lake comparator` using `nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, metadata, and frozen Lean statement files |

## Lean 4 Verification Scope & Manuscript Crosswalk (`v1.12`)

- **Verified deductions:** We verify in Lean 4 the deductions of Theorem 1.2 (`T06`), Corollary 1.3 (`T07` part 1, `T08`, `T09` part 1), Lemma 2.1 (`T02`), and Lemmas 3.1–3.2 (`T05`) as frozen comparator targets, together with Theorem 1.1 as three kernel-checked internal lemmas (`optRiesz_upper_subcrit`, `optRiesz_lower_neg`, `optLog_upper` in `lean/SphericalCrystallization/Theorems/T06_SubcriticalLog.lean`) of the same checked development.
- **Explicit hypotheses (zero custom axioms):** All 11 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`. Lemmas 3.1 and 3.2 (`T05`) use zero external hypotheses and zero manifold data. The geometric hypotheses on `M` are packaged in the `HomogeneousManifold` structure (chart and normal-coordinate estimates of companion paper Sections 2 and 5); Theorem 1.1 uses no other hypothesis. Theorem 1.2 also uses `GaussianUniversalOptimality` (`OpenAI 2026` Thm. 1.1 for `d = 2`; `CKMRV 2022` Thm. 1.4 for `d ∈ {8, 24}`), and Corollary 1.3 in addition uses `GaussianPeriodicUniqueness` (`CKMRV 2022` Thm. 1.4 / Cor. 1.5, in `d ∈ {8, 24}` only; `d = 2` uniqueness is proved unconditionally in `T07`).
- **Explicit boundaries:** The flat Clifford torus `T^2 ⊂ R^4` is verified as a full `HomogeneousManifold 2 4` instance, and concrete `A_2` and `E_8` witnesses are constructed (`NV`). No `HomogeneousManifold` instance is constructed for `S^2`, and the Leech lattice `Λ_24` is not formalized.

| Paper B (`v1.12`) Statement | Lean Target / Declaration | Status |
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
