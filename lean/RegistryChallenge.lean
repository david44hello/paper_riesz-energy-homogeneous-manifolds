-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The definitions and the compared theorems

D. Goel, *Repelling Points' Energy Correction Solved Beyond Spheres in Dimensions 2, 8 and 24*. All numbers of
equations, theorems and sections are those of version 2 of the paper. References:

* [Gru00] P. M. Gruber, *In many cases optimal configurations are almost regular hexagonal*, Rend. Circ. Mat.
  Palermo (2) Suppl. 65 (2000), 121-145.
* [CKMRV22] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *Universal optimality of the E_8 and
  Leech lattices and interpolation formulas*, Ann. of Math. 196 (2022), 983-1082.
* [Ope26a] *An atomic certificate for triangular-lattice universal optimality*, 2026, https://github.com/openai/math.
* [Ope26b] *Universal optimality of the triangular lattice*, 2026, https://github.com/openai/math.
-/

@[expose] public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff Matrix
open MeasureTheory Filter

/-! ### Smooth homogeneous submanifolds of Euclidean space -/

/-- The Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `M ⊂ ℝ^m` is a smooth embedded submanifold of dimension `d` without boundary: near each of its points `M` is the
image of an open subset of `ℝ^d` under a smooth injective map whose derivative is injective at every point and which
takes open sets to relatively open subsets of `M`. -/
def IsSmoothSubmanifold (d : ℕ) {m : ℕ} (M : Set (Euc m)) : Prop :=
  ∀ x ∈ M, ∃ (U : Set (Euc d)) (φ : Euc d → Euc m), IsOpen U ∧ x ∈ φ '' U ∧ ContDiffOn ℝ ∞ φ U ∧
    Set.InjOn φ U ∧ (∀ u ∈ U, Function.Injective (fderiv ℝ φ u)) ∧
    ∀ W ⊆ U, IsOpen W → ∃ V, IsOpen V ∧ φ '' W = M ∩ V

/-- Isometries of `ℝ^m` that preserve `M` act transitively on `M`. -/
def IsExtrinsicallyHomogeneous {m : ℕ} (M : Set (Euc m)) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∃ T : Euc m ≃ᵢ Euc m, T '' M = M ∧ T x = y

/-- The `d`-dimensional surface measure of `M`: Hausdorff measure on `M`, normalized so that it is Lebesgue measure on
`ℝ^d`. -/
noncomputable def surfaceMeasure (d : ℕ) {m : ℕ} (M : Set (Euc m)) : Measure (Euc m) :=
  (Measure.euclideanHausdorffMeasure d).restrict M

/-- The `d`-dimensional volume `A = ℋ^d(M)` of `M`, for sets of finite volume. For a nonempty compact smooth
`d`-dimensional submanifold `M` (`d ≥ 2`), this volume is positive and finite. -/
noncomputable def surfaceArea (d : ℕ) {m : ℕ} (M : Set (Euc m)) : ℝ := (surfaceMeasure d M M).toReal

/-- The normalized surface measure `σ_M = A⁻¹ ℋ^d|_M`, for sets with `0 < A < ∞`. -/
noncomputable def surfaceProb (d : ℕ) {m : ℕ} (M : Set (Euc m)) : Measure (Euc m) :=
  (surfaceMeasure d M M)⁻¹ • surfaceMeasure d M

/-- `γ` is a path in `M` from `x` to `y` with parameter in `[0, 1]`. -/
def IsPathIn {m : ℕ} (M : Set (Euc m)) (x y : Euc m) (γ : ℝ → Euc m) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) M ∧ γ 0 = x ∧ γ 1 = y

/-- The geodesic distance `ϱ_M` on `M`: the infimum of the lengths of paths in `M`, and `⊤` if there is no path of
finite length. -/
noncomputable def geodesicDist {m : ℕ} (M : Set (Euc m)) (x y : Euc m) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → Euc m) (_ : IsPathIn M x y γ), eVariationOn γ (Set.Icc 0 1)

/-- The unit sphere `S^d ⊂ ℝ^(d+1)`. -/
def unitSphere (d : ℕ) : Set (Euc (d + 1)) :=
  Metric.sphere (0 : Euc (d + 1)) 1

/-! ### Lattices of covolume one -/

/-- A lattice in `ℝ^d` of covolume `1`, given by the matrix whose columns are a basis. -/
structure UnitLattice (d : ℕ) where
  basis : Matrix (Fin d) (Fin d) ℝ
  det_abs_one : |basis.det| = 1

/-- The lattice vector with integer coordinates `n`. -/
noncomputable def UnitLattice.point {d : ℕ} (Λ : UnitLattice d) (n : Fin d → ℤ) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (Λ.basis.mulVec (fun i => (n i : ℝ)))

/-- The set of all lattice vectors. -/
def UnitLattice.pointSet {d : ℕ} (Λ : UnitLattice d) : Set (Euc d) :=
  Set.range Λ.point

/-- A linear isometry of `ℝ^d` takes the first lattice to the second one. -/
def UnitLattice.IsIsometric {d : ℕ} (Λ₁ Λ₂ : UnitLattice d) : Prop :=
  ∃ O : Euc d ≃ₗᵢ[ℝ] Euc d, O '' Λ₁.pointSet = Λ₂.pointSet

/-- The dual lattice `Γ^*`, with the matrix `(B⁻¹)ᵀ`. -/
noncomputable def UnitLattice.dual {d : ℕ} (Λ : UnitLattice d) : UnitLattice d where
  basis := (Λ.basis⁻¹)ᵀ
  det_abs_one := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv,
      Λ.det_abs_one, inv_one]

/-- The theta series `Θ_Γ(t) = ∑ exp(-π t ‖v‖²)` of (1.1) for `t > 0`, over all lattice vectors `v`. -/
noncomputable def UnitLattice.thetaSeries {d : ℕ} (Λ : UnitLattice d) (t : ℝ) : ℝ :=
  ∑' n : Fin d → ℤ, Real.exp (-Real.pi * t * ‖Λ.point n‖ ^ 2)

/-- The Epstein zeta function `Z_Γ(s) = ∑ ‖v‖^(-s)` of (1.1) for `s > d`, over all lattice vectors `v ≠ 0`. -/
noncomputable def UnitLattice.epsteinZetaDirect {d : ℕ} (Λ : UnitLattice d) (s : ℝ) : ℝ :=
  ∑' n : Fin d → ℤ, if n = 0 then 0 else ‖Λ.point n‖ ^ (-s)

/-- The factor `K(q) = π^q / Γ(q)` of Mellin's formula. -/
noncomputable def mellinK (q : ℝ) : ℝ :=
  Real.pi ^ q / Real.Gamma q

/-- The Epstein zeta function `Z_Γ(s)` for real `s ≠ d`, as an integral of theta series, with `Z_Γ(0) = -1`. For
`d ≥ 2` this is the analytic continuation of the convergent sum `epsteinZetaDirect`: see `epstein_zeta_continuation`
below. -/
noncomputable def UnitLattice.epsteinZeta {d : ℕ} (Λ : UnitLattice d) (s : ℝ) : ℝ :=
  if s = 0 then (-1 : ℝ)
  else
    let q : ℝ := s / 2
    let p : ℝ := (d : ℝ) / 2
    mellinK q * (-(1 / q) + 1 / (q - p) +
      ∫ t in Set.Ioi (1 : ℝ),
        ((Λ.thetaSeries t - 1) * t ^ (q - 1) +
         (Λ.dual.thetaSeries t - 1) * t ^ (p - q - 1)))

/-- The derivative `Z'_Γ(0)` of the Epstein zeta function at `s = 0`, given by the Frullani--theta integral of
Lemma 2.2 (eq. (2.9)). For `d ≥ 2` this equals the derivative of `epsteinZeta` at `0`: see `epstein_zeta_continuation`
below. -/
noncomputable def UnitLattice.epsteinZetaDerivZero {d : ℕ} (Λ : UnitLattice d) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
    (Λ.thetaSeries t - 1 - t ^ (-(d : ℝ) / 2) + Real.exp (-Real.pi * t)) / t

/-- The length `ℓ_2 = (2 / √3)^(1/2)` of the shortest vectors of the triangular lattice of covolume `1`. -/
noncomputable def hexMinDist : ℝ :=
  Real.sqrt (2 / Real.sqrt 3)

/-- A basis of the triangular lattice: two vectors of length `ℓ_2` at an angle of 60 degrees. -/
noncomputable def triangularBasis : Matrix (Fin 2) (Fin 2) ℝ :=
  !![hexMinDist, hexMinDist / 2; 0, hexMinDist * Real.sqrt 3 / 2]

/-- The triangular lattice `Λ_2 = A_2` of covolume `1`. -/
noncomputable def triangularLattice : UnitLattice 2 where
  basis := triangularBasis
  det_abs_one := by
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr three_pos).ne'
    have hdet : triangularBasis.det = 1 := by
      rw [triangularBasis, Matrix.det_fin_two_of, mul_zero, sub_zero, ← mul_div_assoc, ← mul_assoc, hexMinDist,
        Real.mul_self_sqrt (div_nonneg two_pos.le (Real.sqrt_nonneg 3)), div_mul_cancel₀ _ h3, div_self two_ne_zero]
    rw [hdet, abs_one]

/-- A basis of the lattice `E_8`, in the columns: `2 e_1`, then `e_(j+1) - e_j` for `j = 1, …, 6`, then the vector
with all coordinates `1/2`. -/
noncomputable def e8Basis : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if j.1 = 7 then (1 / 2 : ℝ)
    else if i = j then (if j.1 = 0 then (2 : ℝ) else (1 : ℝ))
    else if i.1 + 1 = j.1 then (-1 : ℝ)
    else 0

/-- The lattice `Λ_8 = E_8`. -/
noncomputable def e8Lattice : UnitLattice 8 where
  basis := e8Basis
  det_abs_one := by
    have htri : e8Basis.BlockTriangular id := fun i j hij => by
      have hlt : j.1 < i.1 := hij
      have hj7 : j.1 ≠ 7 := (hlt.trans_le (Nat.le_of_lt_succ i.2)).ne
      have hne : i ≠ j := fun h => hlt.ne (congrArg Fin.val h.symm)
      have hsucc : i.1 + 1 ≠ j.1 := (hlt.trans (Nat.lt_succ_self i.1)).ne'
      rw [e8Basis, Matrix.of_apply, ite_eq_right hj7, ite_eq_right hne, ite_eq_right hsucc]
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_eight, show e8Basis 0 0 = 2 from rfl,
      show e8Basis 1 1 = 1 from rfl, show e8Basis 2 2 = 1 from rfl, show e8Basis 3 3 = 1 from rfl,
      show e8Basis 4 4 = 1 from rfl, show e8Basis 5 5 = 1 from rfl, show e8Basis 6 6 = 1 from rfl,
      show e8Basis 7 7 = 1 / 2 from rfl, mul_one, mul_one, mul_one, mul_one, mul_one, mul_one,
      mul_one_div_cancel two_ne_zero, abs_one]

/-- `Λ` is the lattice `Λ_d` of Section 1.1: for `d = 2` the triangular lattice and for `d = 8` the lattice `E_8`,
both with the basis given above, and for `d = 24` a lattice that is equal to its dual, in which all squared lengths
are even integers and the shortest nonzero vectors have length `2`. By a theorem of Conway this is the Leech lattice
up to an isometry. In all other dimensions nothing satisfies this condition. -/
def IsMagicLattice : (d : ℕ) → UnitLattice d → Prop
  | 2, Λ => Λ = triangularLattice
  | 8, Λ => Λ = e8Lattice
  | 24, Λ =>
      Λ.dual.pointSet = Λ.pointSet ∧
      (∀ n : Fin 24 → ℤ, ∃ k : ℤ, ‖Λ.point n‖ ^ 2 = 2 * (k : ℝ)) ∧
      (∀ n : Fin 24 → ℤ, n ≠ 0 → (4 : ℝ) ≤ ‖Λ.point n‖ ^ 2) ∧
      (∃ n : Fin 24 → ℤ, ‖Λ.point n‖ ^ 2 = 4)
  | _, _ => False

/-! ### The two published results that some of the theorems use as hypotheses for `d = 8` and `d = 24` -/

/-- The Gaussian energy per point, with the term of the point itself, of the periodic set of all `F i + v`, where `v`
runs through the lattice with the basis `LBasis` and `i` through `m` indices: (1.1) of [CKMRV22]. It has this meaning for
`t > 0`, `m > 0`, linearly independent columns of `LBasis`, and points `F i` that are different modulo the lattice. -/
noncomputable def periodicGaussianEnergy {d m : ℕ}
    (LBasis : Matrix (Fin d) (Fin d) ℝ) (F : Fin m → Euc d) (t : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin m,
    ∑' v : Fin d → ℤ,
      Real.exp (-Real.pi * t *
        ‖F i - F j - (EuclideanSpace.equiv (Fin d) ℝ).symm
          (LBasis.mulVec (fun k => (v k : ℝ)))‖ ^ 2)

/-- Universal optimality for Gaussians: among all periodic sets of density `1` in `ℝ^d` the lattice `Λ` has the
smallest energy for every Gaussian. For `Λ = Λ_8` and `Λ = Λ_24` this is a published result that is used as a
hypothesis, Theorem 1.4 of [CKMRV22]. For `Λ = Λ_2` it is Theorem 1.1 of [Ope26a] and of [Ope26b], and it is proved in
this library. The points `F i` are different modulo the lattice of periods. -/
def GaussianUniversalOptimality {d : ℕ} (Λ : UnitLattice d) : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (LBasis : Matrix (Fin d) (Fin d) ℝ), |LBasis.det| = (m : ℝ) →
    ∀ (F : Fin m → Euc d),
      (∀ i j : Fin m, ∀ v : Fin d → ℤ,
        F i - F j = (EuclideanSpace.equiv (Fin d) ℝ).symm
          (LBasis.mulVec (fun k => (v k : ℝ))) → i = j) →
      ∀ (t : ℝ), 0 < t →
        Λ.thetaSeries t ≤ periodicGaussianEnergy LBasis F t

/-- Published result for `Λ = Λ_8` and `Λ = Λ_24`, used as a hypothesis for `d = 8` and `d = 24` only: among the lattices
of covolume `1` the lattice `Λ` has the smallest value of the theta series at every `t > 0`, and a lattice with the same
value at one `t > 0` is isometric to `Λ`, Corollary 1.5 of [CKMRV22]. -/
def GaussianPeriodicUniqueness {d : ℕ} (Λ : UnitLattice d) : Prop :=
  ∀ (L : UnitLattice d) (t : ℝ), 0 < t →
    Λ.thetaSeries t ≤ L.thetaSeries t ∧
    (L.thetaSeries t = Λ.thetaSeries t → L.IsIsometric Λ)

/-! ### Point sets, energies, near-optimal sequences -/

/-- `N` different points of `M ⊂ ℝ^m`. -/
abbrev Config {m : ℕ} (M : Set (Euc m)) (N : ℕ) : Type :=
  { x : Fin N → Euc m // (∀ i, x i ∈ M) ∧ Function.Injective x }

/-- The ordered Riesz energy `E_s(X_N) = ∑ ‖x_i - x_j‖^(-s)` of (1.2) of different points `x_i`, over all ordered
pairs `i ≠ j`. -/
noncomputable def rieszEnergy {m N : ℕ} (s : ℝ) (x : Fin N → Euc m) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖x i - x j‖ ^ (-s)

/-- The ordered logarithmic energy `E_log(X_N) = -∑ log ‖x_i - x_j‖` of (1.2) of different points `x_i`, over all
ordered pairs `i ≠ j`. -/
noncomputable def logEnergy {m N : ℕ} (x : Fin N → Euc m) : ℝ :=
  - ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else Real.log ‖x i - x j‖

/-- The optimal Riesz energy `E_s(M; N)`: the infimum over all sets of `N` points of `M` for `s > 0`, the supremum for
`s < 0`. The sets `M` of the theorems are compact and infinite, so there are such sets of points, and the energies are
bounded from below for `s > 0` and from above for `s < 0`. -/
noncomputable def optRieszEnergy {m : ℕ} (M : Set (Euc m)) (s : ℝ) (N : ℕ) : ℝ :=
  if 0 < s then sInf { E : ℝ | ∃ X : Config M N, E = rieszEnergy s X.1 }
  else sSup { E : ℝ | ∃ X : Config M N, E = rieszEnergy s X.1 }

/-- The optimal logarithmic energy `E_log(M; N)`: the infimum over all sets of `N` points of `M`, which is finite for
the compact and infinite sets `M` of the theorems. -/
noncomputable def optLogEnergy {m : ℕ} (M : Set (Euc m)) (N : ℕ) : ℝ :=
  sInf { E : ℝ | ∃ X : Config M N, E = logEnergy X.1 }

/-- The continuous Riesz energy `I_s(M) = ∬ ‖x - y‖^(-s) dσ(x) dσ(y)` of (1.3) of a measure `σ`, when the integral
converges (proved in `theorem_1_1_upper_bounds` for `σ = σ_M` and `-2 < s < d`, `s ≠ 0`). -/
noncomputable def contRieszEnergy {m : ℕ} (σ : Measure (Euc m)) (s : ℝ) : ℝ :=
  ∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂σ ∂σ

/-- The continuous logarithmic energy `W_log(M) = -∬ log ‖x - y‖ dσ(x) dσ(y)` of (1.3) of a measure `σ`, when the
integral converges (proved in `theorem_1_1_upper_bounds` for `σ = σ_M`). -/
noncomputable def contLogEnergy {m : ℕ} (σ : Measure (Euc m)) : ℝ :=
  - ∫ x, ∫ y, Real.log ‖x - y‖ ∂σ ∂σ

/-- The sets `X N` are near-optimal for a Riesz exponent `-2 < s < d`, `s ≠ 0` (Section 1.1):
`|E_s(X_N) - E_s(M; N)| = o(N^(1 + s/d))`. -/
def NearOptimalSubcrit {m : ℕ} (M : Set (Euc m)) (d : ℕ) (s : ℝ)
    (X : ∀ N : ℕ, Config M N) : Prop :=
  Tendsto (fun N : ℕ =>
    (rieszEnergy s (X N).1 - optRieszEnergy M s N) / (N : ℝ) ^ (1 + s / (d : ℝ)))
    atTop (nhds 0)

/-- The sets `X N` are near-optimal for the logarithmic energy (Section 1.1):
`|E_log(X_N) - E_log(M; N)| = o(N)`. -/
def NearOptimalLog {m : ℕ} (M : Set (Euc m)) (X : ∀ N : ℕ, Config M N) : Prop :=
  Tendsto (fun N : ℕ => (logEnergy (X N).1 - optLogEnergy M N) / (N : ℝ))
    atTop (nhds 0)

/-- The sets `X N` are near-optimal for some Riesz exponent `-2 < s < d`, `s ≠ 0`, or for the logarithmic energy
(Corollary 1.3). -/
def NearOptimalSubcritOrLog {m : ℕ} (M : Set (Euc m)) (d : ℕ) (X : ∀ N : ℕ, Config M N) : Prop :=
  (∃ s : ℝ, -2 < s ∧ s < (d : ℝ) ∧ s ≠ 0 ∧ NearOptimalSubcrit M d s X) ∨ NearOptimalLog M X

/-! ### The inverse exponential map, windows, hexagonal order -/

/-- For points `x`, `y` with finite geodesic distance: `u` is the initial velocity of a shortest path in `M` from `x` to
`y` that is parametrized by `[0, 1]` with constant speed. If `y` is closer to `x` than the injectivity radius, there is
only one such path, a geodesic, and `u = exp_x⁻¹(y)`. This uniqueness is standard and not proved here. -/
def IsLogVector {m : ℕ} (M : Set (Euc m)) (x y u : Euc m) : Prop :=
  ∃ γ : ℝ → Euc m, IsPathIn M x y γ ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      geodesicDist M (γ s) (γ t) = ENNReal.ofReal |s - t| * geodesicDist M x y) ∧
    HasDerivWithinAt γ u (Set.Ici 0) 0

/-- `L x y` is an initial velocity as in `IsLogVector`, a vector of `ℝ^m`, for all points of `M` with geodesic distance
less than `ρ₀`. If `ρ₀` is at most the injectivity radius, this is `exp_x⁻¹(y)`. -/
def IsInverseExp {m : ℕ} (M : Set (Euc m)) (ρ₀ : ℝ) (L : Euc m → Euc m → Euc m) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, geodesicDist M x y < ENNReal.ofReal ρ₀ → IsLogVector M x y (L x y)

/-- The set `Ξ_{N,x,T}` of (1.9), as a subset of the tangent space at `x` in `ℝ^m`: the vectors `R exp_x⁻¹(y)` for the
points `y` of the configuration with geodesic distance at most `T / R` from `x`. Here `exp_x⁻¹(y)` is `L x y` with `L`
as in `IsInverseExp`, `R > 0`, `T ≥ 0` and `T / R < ρ₀`. -/
def rescaledWindow {m N : ℕ} (M : Set (Euc m)) (L : Euc m → Euc m → Euc m) (R T : ℝ) (X : Fin N → Euc m)
    (x : Euc m) : Set (Euc m) :=
  {v | ∃ j : Fin N, geodesicDist M x (X j) ≤ ENNReal.ofReal (T / R) ∧ v = R • L x (X j)}

/-- The point sets `X N` in `M` are asymptotically regular hexagonal of edge length `σ N`, as in [Gru00], Section 4.3:
there are tolerances `ε N → 0` and exceptional sets `E N` with `o(N)` elements such that every other point has exactly
six other points `y_1, …, y_6` of the set within distance `1.1 σ_N`, and the distances from the point to `y_k` and
from `y_k` to `y_(k+1)` (cyclically) lie between `(1 - ε N) σ_N` and `(1 + ε N) σ_N`. All this holds for the geodesic
distance of `M` and for the chordal distance `‖x - y‖`, with the same six points. -/
def IsAsymptoticallyHexagonalOn {m : ℕ} (M : Set (Euc m)) (σ : ℕ → ℝ) (X : ∀ N : ℕ, Config M N) : Prop :=
  ∃ (ε : ℕ → ℝ) (E : ∀ N : ℕ, Finset (Fin N)),
    Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ((E N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
    ∀ N : ℕ, ∀ i : Fin N, i ∉ E N →
      ∃ nbr : Fin 6 → Fin N, Function.Injective nbr ∧ (∀ k, nbr k ≠ i) ∧
        ∀ dist ∈ ({geodesicDist M, fun x y => ENNReal.ofReal ‖x - y‖} : Set (Euc m → Euc m → ℝ≥0∞)),
          (∀ j : Fin N, dist ((X N).1 i) ((X N).1 j) ≤ ENNReal.ofReal (11 / 10 * σ N) ↔
            j = i ∨ ∃ k, j = nbr k) ∧
          (∀ k, dist ((X N).1 i) ((X N).1 (nbr k)) ∈
            Set.Icc (ENNReal.ofReal ((1 - ε N) * σ N)) (ENNReal.ofReal ((1 + ε N) * σ N))) ∧
          ∀ k, dist ((X N).1 (nbr k)) ((X N).1 (nbr (k + 1))) ∈
            Set.Icc (ENNReal.ofReal ((1 - ε N) * σ N)) (ENNReal.ofReal ((1 + ε N) * σ N))

/-! ### The five compared main theorems (Theorem 1.1, Theorem 1.2, Corollary 1.3 (1)--(3))

Three supporting setting facts of Section 1.1 (`epstein_zeta_continuation`, `leech_lattice_exists`, and
`unit_sphere_is_homogeneous_manifold`) are also proved without external hypotheses in the library
(`SphericalCrystallization.MainTheorems`). -/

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
      atTop ≤ (Γ.epsteinZetaDerivZero : EReal) := by sorry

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
      atTop (𝓝 0) := by sorry

/-- **Corollary 1.3 (1) (Weak convergence to normalized Hausdorff measure).** Let `d ∈ {2, 8, 24}`,
`Λ = Λ_d`, `M` as above, and `(X_N)` near-optimal for some `-2 < s < d`, `s ≠ 0`, or for the logarithmic
energy. Given the published universal optimality of `Λ` for `d = 8` and `d = 24` (`huo`; none for `d = 2`),
the empirical measures `N⁻¹ ∑_{x ∈ X_N} δ_x` converge weakly to `σ_M`. -/
theorem corollary_1_3_uniform_distribution (hs : IsSmoothSubmanifold d M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) {Λ : UnitLattice d} (hΛ : IsMagicLattice d Λ)
    (huo : d ≠ 2 → GaussianUniversalOptimality Λ) (X : ∀ N : ℕ, Config M N)
    (hX : NearOptimalSubcritOrLog M d X) (f : Euc m → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ i : Fin N, f ((X N).1 i)) atTop
      (𝓝 (∫ x, f x ∂surfaceProb d M)) := by sorry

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
                ((X N).1 i), ‖φ v - v‖ ≤ δ N := by sorry

/-- **Corollary 1.3 (3) (Gruber's hexagonal pattern for `d = 2`).** Let `M ⊂ ℝ^m` be a nonempty compact
smooth 2-dimensional extrinsically homogeneous submanifold, and let `(X_N)` be near-optimal for some
`-2 < s < 2`, `s ≠ 0`, or for the logarithmic energy. Then `(X_N)` is asymptotically regular hexagonal
in the sense of Gruber [Gru00, Section 4.3] of edge length `σ_N = √(2 A / (√3 N))`, for both the geodesic
and the chordal distance. Uses zero external hypotheses. -/
theorem corollary_1_3_hexagonal (hs : IsSmoothSubmanifold 2 M) (hh : IsExtrinsicallyHomogeneous M)
    (hc : IsCompact M) (hne : M.Nonempty) (X : ∀ N : ℕ, Config M N)
    (hX : NearOptimalSubcritOrLog M 2 X) :
    IsAsymptoticallyHexagonalOn M (fun N => Real.sqrt (2 * surfaceArea 2 M / (Real.sqrt 3 * N))) X := by sorry

end SphericalCrystallization
