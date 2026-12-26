-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.LiminfLimsup
import SphericalCrystallization.Lattice.Leech
import SphericalCrystallization.Lattice.ZetaContinuation
import SphericalCrystallization.Manifold.Main
import SphericalCrystallization.Manifold.SphereExample
import SphericalCrystallization.Periodic.UniversalOptimality
import SphericalCrystallization.Theorems.T02_LatticePoisson
import SphericalCrystallization.Theorems.T02_MellinEpstein

/-!
# The main theorems, in the order of the paper

D. Goel, *Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24* (version 2).
`M ⊂ ℝ^m` is a nonempty compact smooth submanifold of dimension `d ≥ 2` on which the isometries of `ℝ^m`
that preserve `M` act transitively. Theorem 1.1 holds for every `d ≥ 2` and every covolume-1 lattice `Γ`
with zero external hypotheses. Theorem 1.2 and Corollary 1.3 hold for `d ∈ {2, 8, 24}` and `Λ = Λ_d`;
for `d = 2` there are zero external hypotheses (universal optimality of `A_2` is proved unconditionally),
while for `d ∈ {8, 24}` the hypotheses `huo` (Theorem 1.4 of [CKMRV22]) and `huniq` (Corollary 1.5 of
[CKMRV22], used only in Corollary 1.3(2)) are published results of others.
-/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal
open MeasureTheory Filter

/-! ### Section 1.1: Setting facts (Epstein zeta continuation, Poisson summation, Leech lattice, sphere example) -/

/-- **Analytic continuation, Poisson summation, and derivative at zero of the Epstein zeta function**
(Section 1.1, eq. (1.1), and Lemma 2.2): for every covolume-1 lattice `Λ ⊂ ℝ^d` (`d ≥ 2`), the theta
series converges for `t > 0`, the Dirichlet series converges for `s > d`, the integral in `epsteinZeta`
converges for all real `s`, Poisson summation `Θ_Λ(t) = t^(-d/2) Θ_{Λ^*}(1/t)` holds for `t > 0`, there
is a holomorphic function `Z` on `ℂ \ {d}` agreeing with `epsteinZetaDirect` for real `s > d` and with
`epsteinZeta` for all real `s ≠ d`, `Z_Λ(0) = -1`, and `epsteinZetaDerivZero` is the exact derivative
`Z'_Λ(0)`. Uses zero external hypotheses. -/
theorem epstein_zeta_continuation {d : ℕ} (hd : 2 ≤ d) (Λ : UnitLattice d) :
    (∀ t : ℝ, 0 < t → Summable fun n : Fin d → ℤ => Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)) ∧
    (∀ s : ℝ, (d : ℝ) < s → Summable fun n : Fin d → ℤ => if n = 0 then 0 else ‖Λ.point n‖ ^ (-s)) ∧
    (∀ s : ℝ, IntegrableOn (fun t : ℝ => (Λ.thetaSeries t - 1) * t ^ (s / 2 - 1) +
      (Λ.dual.thetaSeries t - 1) * t ^ ((d : ℝ) / 2 - s / 2 - 1)) (Set.Ioi 1)) ∧
    (∀ t : ℝ, 0 < t → Λ.thetaSeries t = t ^ (-(d : ℝ) / 2) * Λ.dual.thetaSeries t⁻¹) ∧
    (∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {(d : ℂ)}ᶜ ∧
      (∀ s : ℝ, (d : ℝ) < s → Z s = (Λ.epsteinZetaDirect s : ℂ)) ∧
      ∀ s : ℝ, s ≠ d → Z s = (Λ.epsteinZeta s : ℂ)) ∧
    Λ.epsteinZeta 0 = -1 ∧
    HasDerivAt Λ.epsteinZeta Λ.epsteinZetaDerivZero 0 :=
  ⟨fun _ ht => unitLattice_theta_summable Λ ht, fun _ hs => summable_epsteinZetaDirect hd Λ hs,
    integrableOn_epsteinZeta Λ, fun _ ht => unitLattice_theta_poisson Λ ht,
    epsteinZeta_continuation hd Λ, by simp [UnitLattice.epsteinZeta], epsteinZeta_hasDerivAt_zero Λ hd⟩

/-- **Existence of the Leech lattice** (Section 1.1): there is a covolume-1 lattice in `ℝ^24` that is
equal to its dual, in which all squared lengths are even integers and the shortest nonzero vectors have
length `2`. So the condition `IsMagicLattice 24 Λ` is satisfiable. Uses zero external hypotheses. -/
theorem leech_lattice_exists : ∃ Λ : UnitLattice 24, IsMagicLattice 24 Λ :=
  exists_isMagicLattice_twentyFour

/-- **Non-vacuity of the manifold hypotheses** (Section 1.1): for every `d : ℕ`, the unit sphere
`S^d ⊂ ℝ^(d+1)` is a nonempty compact smooth `d`-dimensional extrinsically homogeneous submanifold. -/
theorem unit_sphere_is_homogeneous_manifold (d : ℕ) :
    IsSmoothSubmanifold d (unitSphere d) ∧ IsExtrinsicallyHomogeneous (unitSphere d) ∧
    IsCompact (unitSphere d) ∧ (unitSphere d).Nonempty :=
  ⟨isSmoothSubmanifold_unitSphere d, isExtrinsicallyHomogeneous_unitSphere d,
    isCompact_sphere _ _, unitSphere_nonempty d⟩

/-! ### Section 1.2: Main results (Theorem 1.1, Theorem 1.2, Corollary 1.3) -/

variable {d m : ℕ} {M : Set (Euc m)}

/-- **Theorem 1.1 (Upper bounds from any lattice), eqs. (1.4)--(1.6).** Let `d ≥ 2`, let `M ⊂ ℝ^m` be a
nonempty compact smooth `d`-dimensional extrinsically homogeneous submanifold, and let `Γ ⊂ ℝ^d` be any
covolume-1 lattice. Then the `d`-dimensional volume `A = ℋ^d(M)` is positive and finite, the continuous
Riesz energy integral `I_s(M)` (`-2 < s < d`, `s ≠ 0`) and continuous logarithmic energy integral `W_log(M)`
converge, and:
- eq. (1.4): for `0 < s < d`, `limsup_{N → ∞} (E_s(M; N) - I_s(M) N²) / (A^(-s/d) N^(1+s/d)) ≤ Z_Γ(s)`;
- eq. (1.5): for `-2 < s < 0`, `liminf_{N → ∞} (E_s(M; N) - I_s(M) N²) / (A^(-s/d) N^(1+s/d)) ≥ Z_Γ(s)`;
- eq. (1.6): `limsup_{N → ∞} (E_log(M; N) - W_log(M) N² + (1/d) N log N - ((log A)/d) N) / N ≤ Z'_Γ(0)`.
Uses zero external hypotheses. -/
theorem theorem_1_1_upper_bounds (hd : 2 ≤ d) (hs : IsSmoothSubmanifold d M)
    (hh : IsExtrinsicallyHomogeneous M) (hc : IsCompact M) (hne : M.Nonempty) (Γ : UnitLattice d) :
    (0 < surfaceArea d M ∧ surfaceMeasure d M M ≠ ⊤) ∧
    (∀ s : ℝ, -2 < s → s < (d : ℝ) → s ≠ 0 →
      Integrable (fun p : Euc m × Euc m => ‖p.1 - p.2‖ ^ (-s))
        ((surfaceProb d M).prod (surfaceProb d M))) ∧
    Integrable (fun p : Euc m × Euc m => Real.log ‖p.1 - p.2‖)
      ((surfaceProb d M).prod (surfaceProb d M)) ∧
    (∀ s : ℝ, 0 < s → s < (d : ℝ) →
      Filter.limsup (fun N : ℕ =>
        (((optRieszEnergy M s N - contRieszEnergy (surfaceProb d M) s * (N : ℝ) ^ 2) /
          (surfaceArea d M ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) : ℝ) : EReal))
        atTop ≤ (Γ.epsteinZeta s : EReal)) ∧
    (∀ s : ℝ, -2 < s → s < 0 →
      (Γ.epsteinZeta s : EReal) ≤
      Filter.liminf (fun N : ℕ =>
        (((optRieszEnergy M s N - contRieszEnergy (surfaceProb d M) s * (N : ℝ) ^ 2) /
          (surfaceArea d M ^ (-s / (d : ℝ)) * (N : ℝ) ^ (1 + s / (d : ℝ))) : ℝ) : EReal))
        atTop) ∧
    Filter.limsup (fun N : ℕ =>
      (((optLogEnergy M N - contLogEnergy (surfaceProb d M) * (N : ℝ) ^ 2 +
        (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) -
        (Real.log (surfaceArea d M) / (d : ℝ)) * (N : ℝ)) / (N : ℝ) : ℝ) : EReal))
      atTop ≤ (Γ.epsteinZetaDerivZero : EReal) :=
  upper_bounds_from_lattice hd hs hh hc hne Γ

/-- **Theorem 1.2 (Exact second-order terms), eqs. (1.7)--(1.8).** Let `d ∈ {2, 8, 24}`, let `Λ = Λ_d`
(`IsMagicLattice d Λ`), and let `M ⊂ ℝ^m` be a nonempty compact smooth `d`-dimensional extrinsically
homogeneous submanifold. Given the published Gaussian universal optimality of `Λ` for `d = 8` and `d = 24`
(`huo`, Theorem 1.4 of [CKMRV22]; for `d = 2` no external hypothesis is used):
- eq. (1.7): for `-2 < s < d`, `s ≠ 0`, `E_s(M; N) = I_s(M) N² + A^(-s/d) Z_Λ(s) N^(1+s/d) + o(N^(1+s/d))`;
- eq. (1.8): `E_log(M; N) = W_log(M) N² - (1/d) N log N + ((1/d) log A + Z'_Λ(0)) N + o(N)`. -/
theorem theorem_1_2_exact_second_order (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : d ≠ 2 → GaussianUniversalOptimality Λ) :
    (∀ s : ℝ, -2 < s → s < (d : ℝ) → s ≠ 0 →
      Tendsto (fun N : ℕ =>
        (optRieszEnergy M s N - contRieszEnergy (surfaceProb d M) s * (N : ℝ) ^ 2 -
          surfaceArea d M ^ (-s / (d : ℝ)) * Λ.epsteinZeta s * (N : ℝ) ^ (1 + s / (d : ℝ))) /
          (N : ℝ) ^ (1 + s / (d : ℝ)))
        atTop (𝓝 0)) ∧
    Tendsto (fun N : ℕ =>
      (optLogEnergy M N - contLogEnergy (surfaceProb d M) * (N : ℝ) ^ 2 +
        (1 / (d : ℝ)) * (N : ℝ) * Real.log (N : ℝ) -
        (Real.log (surfaceArea d M) / (d : ℝ) + Λ.epsteinZetaDerivZero) * (N : ℝ)) / (N : ℝ))
      atTop (𝓝 0) :=
  exact_second_order hs hh hc hne hΛ (hΛ.gaussianUniversalOptimality huo)

/-- **Corollary 1.3 (1) (Weak convergence to normalized Hausdorff measure).** Let `d ∈ {2, 8, 24}`,
`Λ = Λ_d`, `M` as above, and `(X_N)` near-optimal for some `-2 < s < d`, `s ≠ 0`, or for the logarithmic
energy. Given the published universal optimality of `Λ` for `d = 8` and `d = 24` (`huo`; none for `d = 2`),
the empirical measures `N⁻¹ ∑_{x ∈ X_N} δ_x` converge weakly to `σ_M`. -/
theorem corollary_1_3_uniform_distribution (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : d ≠ 2 → GaussianUniversalOptimality Λ) (X : ∀ N : ℕ, Config M N)
    (hX : NearOptimalSubcritOrLog M d X) (f : Euc m → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i)) atTop
      (𝓝 (∫ x, f x ∂surfaceProb d M)) :=
  uniform_distribution hs hh hc hne hΛ (hΛ.gaussianUniversalOptimality huo) X hX.toNearOptimalAny f hf

/-- **Corollary 1.3 (2) (Local lattice crystallization).** Let `d ∈ {2, 8, 24}`, `Λ = Λ_d`, `M` as above,
and `(X_N)` near-optimal for some `-2 < s < d`, `s ≠ 0`, or for the logarithmic energy. Given, for `d = 8`
and `d = 24`, the published universal optimality of `Λ` (`huo`, [CKMRV22] Thm. 1.4) and lattice uniqueness
(`huniq`, [CKMRV22] Cor. 1.5; neither is used for `d = 2`): there exists a radius `ρ₀ > 0` and a
constant-speed shortest-path initial-velocity selection `L` (`IsInverseExp M ρ₀ L`, matching `exp_x⁻¹`
below the injectivity radius), and for any such `(ρ₀, L)` there exist `T_N → ∞`, `δ_N → 0`, and exceptional
sets `E_N` with `#E_N / N → 0` such that for every `N ≥ 2` we have `0 < T_N`, `T_N / R < ρ₀`, and around
every `x ∈ X_N \ E_N` a linear isometry `O` onto `T_x M` and a bijection `φ` from the rescaled window
`Ξ_{N,x,T_N}` of (1.9) to `O Λ ∩ closedBall 0 T_N` moving every point by at most `δ_N`. -/
theorem corollary_1_3_local_crystallization (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : d ≠ 2 → GaussianUniversalOptimality Λ) (huniq : d ≠ 2 → GaussianPeriodicUniqueness Λ)
    (X : ∀ N : ℕ, Config M N) (hX : NearOptimalSubcritOrLog M d X) :
    (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ L : Euc m → Euc m → Euc m, IsInverseExp M ρ₀ L) ∧
    ∀ {ρ₀ : ℝ}, 0 < ρ₀ → ∀ L : Euc m → Euc m → Euc m, IsInverseExp M ρ₀ L →
      ∃ (T δ : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
        Tendsto T atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
        ∀ N : ℕ, 2 ≤ N →
          0 < T N ∧ T N / ((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ)) < ρ₀ ∧
          ∀ i : Fin N, i ∉ E N →
            ∃ (O : Euc d →ₗᵢ[ℝ] Euc m) (φ : Euc m → Euc m),
              Set.range O = tangentConeAt ℝ M ((X N).1 i) ∧
              Set.BijOn φ
                (rescaledWindow M L (((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ))) (T N) (X N).1 ((X N).1 i))
                (O '' (Λ.pointSet ∩ Metric.closedBall 0 (T N))) ∧
              ∀ v ∈ rescaledWindow M L (((N : ℝ) / surfaceArea d M) ^ (1 / (d : ℝ))) (T N) (X N).1
                ((X N).1 i), ‖φ v - v‖ ≤ δ N :=
  ⟨⟨1, one_pos, exists_isInverseExp hs hh hc 1⟩,
    fun hρ L hL => local_crystallization hs hh hc hne hΛ (hΛ.gaussianUniversalOptimality huo) huniq X
      hX.toNearOptimalAny hρ L hL⟩

/-- **Corollary 1.3 (3) (Gruber's hexagonal pattern for `d = 2`).** Let `M ⊂ ℝ^m` be a nonempty compact
smooth 2-dimensional extrinsically homogeneous submanifold, and let `(X_N)` be near-optimal for some
`-2 < s < 2`, `s ≠ 0`, or for the logarithmic energy. Then `(X_N)` is asymptotically regular hexagonal
in the sense of Gruber [Gru00, Section 4.3] of edge length `σ_N = √(2 A / (√3 N))`, for both the geodesic
and the chordal distance. Uses zero external hypotheses. -/
theorem corollary_1_3_hexagonal (hs : IsSmoothSubmanifold 2 M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) (X : ∀ N : ℕ, Config M N)
    (hX : NearOptimalSubcritOrLog M 2 X) :
    IsAsymptoticallyHexagonalOn M (fun N => Real.sqrt (2 * surfaceArea 2 M / (Real.sqrt 3 * N))) X :=
  hexagonal_on_surface hs hh hc hne gaussianUniversalOptimality_triangularLattice X hX.toNearOptimalAny

end SphericalCrystallization
