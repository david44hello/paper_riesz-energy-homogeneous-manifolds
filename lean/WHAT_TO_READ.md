# What to read

This guide explains what the Lean files prove about *Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24* and where to look. Section, theorem and equation numbers are those of version 2 of the paper ([doi:10.5281/zenodo.25542462](https://doi.org/10.5281/zenodo.25542462)).

## The short version

1. Theorem 1.1, Theorem 1.2, and Corollary 1.3 (parts 1, 2, and 3) are proved as five compared theorems in Lean. Three supporting facts on the setting of Section 1.1 (the analytic continuation, Poisson summation, and derivative at zero of the Epstein zeta function; the existence of the Leech lattice; and the unit sphere example) are also proved without external hypotheses in `SphericalCrystallization/MainTheorems.lean`.
2. No step of the paper is a hypothesis. Theorem 1.1 holds for every dimension $d \ge 2$ and every covolume-1 lattice $\Gamma$ with no external theorem hypothesis. For $d = 2$, none of the compared theorems takes an external hypothesis. For $d = 8$ and $d = 24$, two published results of others appear as explicit theorem hypotheses, and only where a theorem needs them.
3. To trust the result you need to read `RegistryChallenge.lean`. It has all definitions and the five compared main statements in one file, and it imports Mathlib only. Lean, `nanoda`, and `lake comparator` check the rest.

The comments above the compared theorems name the external hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The two published hypotheses

| Name in Lean | What it says | Source | Used in |
| --- | --- | --- | --- |
| `GaussianUniversalOptimality Λ` | Among all periodic sets of density 1 in $\mathbb{R}^d$ the lattice $\Lambda$ has the smallest energy for every Gaussian | $d = 8, 24$: Cohn, Kumar, Miller, Radchenko, Viazovska, [Ann. of Math. 196 (2022)](https://doi.org/10.4007/annals.2022.196.3.3), Theorem 1.4 | Theorem 1.2, Corollary 1.3 (1) and (2), for $d = 8$ and $d = 24$ only |
| `GaussianPeriodicUniqueness Λ` | Among all lattices of covolume 1 the lattice $\Lambda$ has the smallest value of the theta series at every $t > 0$, and only its rotated and reflected copies have the same value at any $t > 0$ | $d = 8, 24$: the same paper in Ann. of Math., Corollary 1.5 | Corollary 1.3 (2), for $d = 8$ and $d = 24$ only |

For $d = 2$, Gaussian universal optimality among periodic configurations of density 1 is proved without external hypotheses as `gaussianUniversalOptimality_triangularLattice` in `SphericalCrystallization/Periodic/UniversalOptimality.lean`, resting on the public Lean proof of *An atomic certificate for triangular-lattice universal optimality* (Theorem 1.1) at [openai/math](https://github.com/openai/math) (included in `SphericalCrystallization/External/Triangular`). In $d = 2$, the lattice rigidity needed for crystallization is proved internally in `SphericalCrystallization/Theorems/T07_EquidistRigidity.lean` (`t07_part3_dim2_uniqueness`), which classifies unit-covolume lattices whose squared lengths become even integers after scaling by $3^{1/4}$.

## The compared statements

`RegistryChallenge.lean` repeats the definitions of `SphericalCrystallization/Defs.lean` and states the five compared main theorems with open proofs. The library proves the same statements under the same names in `SphericalCrystallization/MainTheorems.lean`, and `RegistrySolution.lean` collects them. All names begin with `SphericalCrystallization.`

| Paper | Lean | External hypotheses |
| --- | --- | --- |
| Theorem 1.1, eqs. (1.4)–(1.6) | `theorem_1_1_upper_bounds` | none |
| Theorem 1.2, eqs. (1.7)–(1.8) | `theorem_1_2_exact_second_order` | `GaussianUniversalOptimality Λ` for $d \in \{8, 24\}$ only (none for $d = 2$) |
| Corollary 1.3 (1) | `corollary_1_3_uniform_distribution` | `GaussianUniversalOptimality Λ` for $d \in \{8, 24\}$ only (none for $d = 2$) |
| Corollary 1.3 (2), eq. (1.9) | `corollary_1_3_local_crystallization` | `GaussianUniversalOptimality Λ` and `GaussianPeriodicUniqueness Λ` for $d \in \{8, 24\}$ only (none for $d = 2$) |
| Corollary 1.3 (3) | `corollary_1_3_hexagonal` | none |

### Supporting setting facts proved in the library

The following three facts on the setting of Section 1.1 are also proved without external hypotheses in `SphericalCrystallization/MainTheorems.lean` (audited by `scripts/audit.py` and `PrintAxioms.lean`, outside `RegistryChallenge.lean`):

| Paper | Lean | External hypotheses |
| --- | --- | --- |
| Section 1.1, eq. (1.1), Lemma 2.2 (Epstein zeta continuation, Poisson summation, $Z'_\Gamma(0)$) | `epstein_zeta_continuation` | none |
| Section 1.1 (existence of the Leech lattice $\Lambda_{24}$) | `leech_lattice_exists` | none |
| Section 1.1 (unit sphere $S^d$ example) | `unit_sphere_is_homogeneous_manifold` | none |

## The definitions

All compared definitions stand in `SphericalCrystallization/Defs.lean` (and identically in `RegistryChallenge.lean`):

1. **The manifold.** `Euc n` is $\mathbb{R}^n$. `IsSmoothSubmanifold d M` says that near each of its points $M$ is the image of an open set of $\mathbb{R}^d$ under a smooth injective immersion that is open onto its image in $M$. `IsExtrinsicallyHomogeneous M` says that isometries of $\mathbb{R}^m$ preserving $M$ act transitively on $M$. `surfaceMeasure` is $\mathcal{H}^d|_M$, `surfaceArea` is `(surfaceMeasure d M M).toReal` (interpreted as $A = \mathcal{H}^d(M)$ under $0 < A < \infty$), and `surfaceProb` is $\sigma_M = A^{-1}\mathcal{H}^d|_M$. `geodesicDist` is $\varrho_M$, the extended-nonnegative-real infimum of lengths (`eVariationOn`) of paths in $M$, and $\top$ when no finite-length path connects the points.
2. **Lattices.** A `UnitLattice d` is a matrix $B$ with $|\det B| = 1$ whose columns form a basis. `triangularLattice` ($A_2$) and `e8Lattice` ($E_8$) are given explicitly by their matrices. `IsMagicLattice d Λ` holds for $d = 2$ ($\Lambda = A_2$), $d = 8$ ($\Lambda = E_8$), and $d = 24$ (self-dual, even squared lengths, shortest nonzero length $2$). By Conway's classical classification theorem (mathematical background, not one of the compared statements), those properties characterize the Leech lattice up to isometry; `leech_lattice_exists` constructs a concrete witness via the extended binary Golay code.
3. **Theta series and Epstein zeta function.** `thetaSeries` is $\Theta_\Gamma(t)$ ($t > 0$) and `epsteinZetaDirect` is $\sum_{v \in \Gamma \setminus \{0\}} |v|^{-s}$ of (1.1) (real $s > d$). `epsteinZeta` is the analytically continued $Z_\Gamma(s)$ for real $s \neq d$ with $Z_\Gamma(0) = -1$, and `epsteinZetaDerivZero` is the Frullani–theta integral for $Z'_\Gamma(0)$ of (2.9). `epstein_zeta_continuation` states convergence of the theta series ($t > 0$), the real Dirichlet series ($s > d$), and the integral defining `epsteinZeta` (all real $s$), Poisson summation $\Theta_\Gamma(t) = t^{-d/2}\Theta_{\Gamma^*}(t^{-1})$, existence of a holomorphic continuation on $\mathbb{C} \setminus \{d\}$ agreeing with `epsteinZetaDirect` for real $s > d$ and `epsteinZeta` for real $s \neq d$, $Z_\Gamma(0) = -1$, and `HasDerivAt Λ.epsteinZeta Λ.epsteinZetaDerivZero 0` (integrability of the derivative integral is proved separately in `lattice_mellin_integrands_integrableOn`).
4. **Energies and near-optimality.** `Config M N` is an injective map $\mathrm{Fin}\,N \to M$. `rieszEnergy` and `logEnergy` are the ordered sums (1.2). `optRieszEnergy` is the real infimum for $s > 0$ and the real supremum for $s \le 0$ (all compared Riesz theorems exclude $s = 0$); `optLogEnergy` is the real infimum of `logEnergy`. `contRieszEnergy` and `contLogEnergy` are $I_s(M)$ and $W_{\log}(M)$ of (1.3). `NearOptimalSubcrit`, `NearOptimalLog`, and `NearOptimalSubcritOrLog` express $|E_s(X_N) - E_s(M; N)| = o(N^{1+s/d})$ for a fixed $-2 < s < d$, $s \neq 0$, or $|E_{\log}(X_N) - E_{\log}(M; N)| = o(N)$.
5. **Inverse exponential map, windows, and hexagonal order.** `IsLogVector` and `IsInverseExp` characterize initial-velocity selections of constant-speed shortest paths below a radius $\rho_0 > 0$. For $R>0$, $T\ge 0$ and $T/R<\rho_0$, `rescaledWindow` represents $\Xi_{N, x, T}$ of (1.9) by ambient initial-velocity vectors in $\mathbb{R}^m$, while the comparison lattice is placed in the embedded tangent space `tangentConeAt ℝ M x` via a linear isometry $O_x$. `IsAsymptoticallyHexagonalOn` states Gruber's asymptotically regular hexagonal condition ([Gru00], Section 4.3) simultaneously for geodesic and chordal distances with the same six neighbors.

## Where the proofs live

- `SphericalCrystallization/Manifold/`: Unconditional construction (`Assembly.lean`, `Graph.lean`, `VolChart.lean`, `Geodesic.lean`, `LogMap.lean`, `Shift.lean`, `Recenter.lean`) of all geometric estimates (bi-Lipschitz volume-preserving chart atlases, Ahlfors regularity, tangent graphs, normal-coordinate frame transitions) for every compact nonempty smooth extrinsically homogeneous $d$-submanifold ($d \ge 1$). `SphereExample.lean` proves smoothness, nonemptiness and homogeneity. `MainTheorems.lean` adds compactness via `isCompact_sphere` for the unit sphere $S^d \subset \mathbb{R}^{d+1}$.
- `SphericalCrystallization/Lattice/`: Explicit construction of the Leech lattice via the extended binary Golay code (`Leech.lean`) and complex holomorphic continuation of the Epstein zeta function (`ZetaContinuation.lean`).
- `SphericalCrystallization/Theorems/`:
  - `T01_RowIntegralBochner.lean`: Row integral $b(u)$ for $d\ge 2$ and $u>0$. For $d,N\ge 2$ and $t>0$, the Gaussian background bound $B_N(t) \le C t^{-d/2}$ and Bochner nonnegativity $D_N(t) \ge 0$.
  - `T02_LatticePoisson.lean`, `T02_ScalarMellin.lean`, `T02_MellinEpstein.lean`: $d$-dimensional Gaussian Poisson summation, Mellin identities for configurations (Lemma 2.1) and lattices (Lemma 2.2), and $Z'_\Gamma(0)$ derivative proof.
  - `T03_Periodization.lean`, `T03_GaussianSaturation.lean`: For `IsMagicLattice d Λ`, the universal Gaussian lower bounds use `GaussianUniversalOptimality Λ`. Shell saturation also requires a sequence attaining the lattice energy expansion.
  - `T05_DualFloorBoxDisc.lean`: Norm-floor lattice density via totally real number fields (Lemma 3.1) and polylogarithmic box discrepancy (Lemma 3.2).
  - `T06_FlatCubeModel.lean`, `T06_FlatCubeBounds.lean`, `T06_FlatCubeAsymptotics.lean`, `T06_LargeTLimit.lean`, `T06_RandomCube.lean`, `T06_ManifoldTiling.lean`, `T06_RandomTiling.lean`, `T06_LatticeContinuity.lean`, `T06_SubcriticalLog.lean`: Unbiased random tiling and dyadic seam cells (Lemma 4.1). For $0<a<2$ the normalized moment of the scaled seam diameters is $O(R^{a/d-1})$. This suffices for the main theorems. The three sharper rates in (4.3) are outside the formalization. These files also cover double box integration by parts and low/intermediate frequency bounds (Lemma 5.1), curved cubes and $L \to \infty$ limit (Lemma 5.2), lattice approximation, and Theorems 1.1 and 1.2.
  - `T07_EquidistRigidity.lean`, `T08_*.lean`, `T09_GruberStolarsky.lean`: Macroscopic equidistribution, $d = 2$ scaled-even lattice classification, local lattice crystallization, and Gruber's hexagonal pattern (Corollary 1.3).
- `SphericalCrystallization/Periodic/` & `SphericalCrystallization/External/Triangular/`: Proof of `GaussianUniversalOptimality triangularLattice` ($d = 2$) without external hypotheses.

Some internal comments in supporting library files retain theorem numbers from the companion manuscript `[Goe26]`; `RegistryChallenge.lean`, `CLAIM_MAP.tsv`, and this guide use version 2 numbering throughout.

## Checks

- **Lean 4 (`v4.35.0`)**: `scripts/check.sh` builds the library, challenge, and solution; `scripts/audit.py` generates and checks the mapped `#print axioms` reports against `AUDIT.md`; `PrintAxioms.lean` provides a standalone inspection file for the five compared declarations and the three supporting setting theorems.
- **`nanoda`**: An independent Lean 4 proof checker that verifies the exported environment independently of Lean's kernel.
- **`lake comparator`**: Verifies that the proved declarations in `RegistrySolution` match the open statements in `RegistryChallenge.lean` definitionally and depend only on `[propext, Classical.choice, Quot.sound]`.

## Differences from the paper and what is not formalized

- Theorem 1.1 states the $\limsup$ and $\liminf$ inequalities (1.4)–(1.6) in `EReal` (`[-\infty, +\infty]`), avoiding the default-value issues of real-valued $\limsup$ and $\liminf$ for sequences without suitable bounds, and also explicitly establishes $0 < A < \infty$ and integrability of $I_s(M)$ and $W_{\log}(M)$.
- The manifold $M$ is explicitly assumed nonempty (`hne : M.Nonempty`).
- The inverse exponential map is given by any choice of initial velocities of constant-speed shortest paths (`IsInverseExp`). For $R>0$, $T\ge 0$ and $T/R<\rho_0$, `rescaledWindow` holds scaled ambient initial-velocity vectors in $\mathbb{R}^m$, while the comparison lattice is placed in the embedded tangent space `tangentConeAt ℝ M x` via a linear isometry $O_x : \mathbb{R}^d \to_{\mathrm{isom}} T_x M$. Corollary 1.3 (2) ensures these bounds for the chosen windows when $N\ge 2$. Uniqueness of minimizing geodesics below the injectivity radius is not formalized.
- In Corollary 1.3 (3), the hexagonal condition holds simultaneously for both the geodesic and chordal distances with the same six neighbors and a single tolerance sequence $\varepsilon_N \to 0$.
- Not formalized: that the singularity of $Z_\Gamma(s)$ at $s = d$ is a simple pole or its residue (and series agreement on complex $\operatorname{Re} s > d$ beyond real $s > d$), the numerical experiments in Figure 2(b)–(c), and the open questions and remarks of Section 7.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
