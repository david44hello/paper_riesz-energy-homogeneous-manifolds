# Notes on scope

## Hypotheses

No step of the paper is a hypothesis. In particular, all geometric estimates for nonempty compact smooth extrinsically homogeneous $d$-submanifolds (bi-Lipschitz volume-preserving chart atlases, Ahlfors regularity, and normal-coordinate estimates) are proved without external hypotheses in `SphericalCrystallization/Manifold/`, and the Gaussian background bounds for $d \ge 2$ are proved in `SphericalCrystallization/Theorems/T01_RowIntegralBochner.lean`, directly from `IsSmoothSubmanifold`, `IsExtrinsicallyHomogeneous`, `IsCompact`, and `Nonempty`.

The two published results that appear as hypotheses, `GaussianUniversalOptimality` and `GaussianPeriodicUniqueness`, are named in [WHAT_TO_READ.md](WHAT_TO_READ.md) with their sources (`[CKMRV22]`, Theorem 1.4 and Corollary 1.5). They are ordinary theorem hypotheses, and there are no custom Lean axioms — only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- `GaussianUniversalOptimality Λ` compares $\Lambda$ with a union of finitely many translates of a lattice, at density 1, for each Gaussian ($t > 0$). The translates are distinct modulo the lattice, and the energy includes the diagonal term $1$ on both sides.
- `GaussianPeriodicUniqueness Λ` compares $\Lambda$ with other unit-covolume lattices only.
- Both hypotheses are used for $d \in \{8, 24\}$ only (`d ≠ 2 → ...`). For $d = 2$, Gaussian universal optimality among periodic configurations of density 1 is proved without external hypotheses in `SphericalCrystallization/Periodic/UniversalOptimality.lean`, and the lattice rigidity needed for crystallization is proved internally in `SphericalCrystallization/Theorems/T07_EquidistRigidity.lean` (classifying unit-covolume lattices whose squared lengths become even integers after scaling by $3^{1/4}$).
- Two of the five compared theorems (`theorem_1_1_upper_bounds` for all $d \ge 2$ and all covolume-1 lattices $\Gamma$, and `corollary_1_3_hexagonal` for $d = 2$) and all three supporting setting theorems proved in `SphericalCrystallization/MainTheorems.lean` (`epstein_zeta_continuation`, `leech_lattice_exists`, `unit_sphere_is_homogeneous_manifold`) have zero external hypotheses.

## Reading the main theorems

- In `theorem_1_2_exact_second_order`, `corollary_1_3_uniform_distribution`, and `corollary_1_3_local_crystallization`, the dimension $d$ is constrained through `IsMagicLattice d Λ`, which holds only for $d \in \{2, 8, 24\}$.
- `unit_sphere_is_homogeneous_manifold` confirms that the unit sphere $S^d \subset \mathbb{R}^{d+1}$ satisfies all manifold hypotheses for every $d$, and `leech_lattice_exists` constructs a witness for `IsMagicLattice 24 Λ`.
- `NearOptimalSubcritOrLog M d X` requires a single fixed exponent $-2 < s < d$, $s \neq 0$, or the logarithmic energy, for all $N$ in the sequence `(X N)`.
- In `theorem_1_1_upper_bounds`, the limits superior and inferior in eqs. (1.4)–(1.6) are stated in `EReal` (`[-\infty, +\infty]`), so `Filter.limsup ≤ c` is equivalent to `∀ η > 0, ∀ᶠ N, f N ≤ c + η` without any boundedness-below caveat.

## Conventions

- **Values outside of the domain.** For the real-valued expressions used here, division by zero, `Real.log 0`, non-summable `tsum`s, and non-integrable Bochner integrals have value $0$, and real `sInf`/`sSup` require nonempty sets with appropriate one-sided bounds. By contrast, `geodesicDist` uses an `ENNReal` infimum (returning $\top$ when no finite-length path connects the points), `ENNReal.toReal` maps $\top$ to $0$, and `EReal` `limsup`/`liminf` take values in $[-\infty, +\infty]$. The theorem hypotheses and supporting lemmas prevent these conventions from trivializing any compared statement: nonempty compact smooth submanifolds of dimension $d \ge 2$ are infinite (so `Config M N` is nonempty for every $N$ and optimal discrete energies are bounded on the relevant side), discrete energies sum over off-diagonal pairs $i \neq j$ of distinct points (avoiding zero distances), `theorem_1_1_upper_bounds` explicitly proves $0 < A < \infty$ and integrability of $I_s(M)$ (`-2 < s < d`, `s ≠ 0`) and $W_{\log}(M)$, and `epstein_zeta_continuation` proves convergence of $\Theta_\Gamma(t)$ ($t > 0$), `epsteinZetaDirect` (real $s > d$), and the integral defining `epsteinZeta` (all real $s$), as well as `HasDerivAt Λ.epsteinZeta Λ.epsteinZetaDerivZero 0`.
- **Infimum and supremum.** `optRieszEnergy` uses real `sInf` for $s > 0$ and real `sSup` for $s \le 0$; `optLogEnergy` is a real infimum. All compared Riesz-energy assertions exclude $s = 0$ (logarithmic energy is treated separately, and `epstein_zeta_continuation` explicitly treats $s = 0$).
- **Ordered pairs.** Discrete energies sum over ordered pairs $i \neq j$, as in (1.2).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
