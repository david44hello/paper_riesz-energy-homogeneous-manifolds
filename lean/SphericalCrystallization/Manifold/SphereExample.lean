-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SphericalCrystallization.Manifold.Defs
public import SphericalCrystallization.Sphere.Defs
import SphericalCrystallization.Sphere.Frame
import SphericalCrystallization.Sphere.Atlas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The unit spheres are homogeneous submanifolds -/

public section

namespace SphericalCrystallization

open scoped Topology ENNReal ContDiff
open MeasureTheory Filter

/-- The tangent vector at `x` with the given coordinates in the frame of `tanCoord`. -/
private noncomputable def tanLift {d : ℕ} (x : Euc (d + 1)) : Euc d →L[ℝ] Euc (d + 1) :=
  LinearMap.toContinuousLinearMap ((frameIso x).toLinearEquiv.toLinearMap ∘ₗ addZero d)

private noncomputable def tanCoordL {d : ℕ} (x : Euc (d + 1)) : Euc (d + 1) →L[ℝ] Euc d :=
  LinearMap.toContinuousLinearMap (dropLast d ∘ₗ (frameIso x).toLinearEquiv.toLinearMap)

private theorem tanLift_apply {d : ℕ} (x : Euc (d + 1)) (u : Euc d) :
    tanLift x u = frameIso x (addZero d u) := rfl

private theorem tanCoord_tanLift {d : ℕ} (x : Euc (d + 1)) (u : Euc d) : tanCoord x (tanLift x u) = u := by
  rw [tanLift_apply, tanCoord, frameIso_frameIso, dropLast_addZero]

private theorem norm_tanLift {d : ℕ} (x : Euc (d + 1)) (u : Euc d) : ‖tanLift x u‖ = ‖u‖ := by
  rw [tanLift_apply, LinearIsometryEquiv.norm_map, norm_addZero]

private theorem inner_tanLift {d : ℕ} {x : Euc (d + 1)} (hx : x ∈ unitSphere d) (u : Euc d) :
    @inner ℝ _ _ x (tanLift x u) = 0 := by
  rw [← LinearIsometryEquiv.inner_map_map (frameIso x), tanLift_apply, frameIso_frameIso, frameIso_self hx,
    real_inner_smul_left, inner_pole]
  simp

private theorem sideSign_mul_self {d : ℕ} (x : Euc (d + 1)) : sideSign x * sideSign x = 1 := by
  unfold sideSign; split_ifs <;> norm_num

private theorem tanLift_tanCoord_add {d : ℕ} {x : Euc (d + 1)} (hx : x ∈ unitSphere d) (y : Euc (d + 1)) :
    tanLift x (tanCoord x y) + (@inner ℝ _ _ x y) • x = y := by
  have h1 : @inner ℝ _ _ x y = -sideSign x * frameIso x y (Fin.last d) := by
    rw [← LinearIsometryEquiv.inner_map_map (frameIso x) x y, frameIso_self hx, real_inner_smul_left,
      inner_pole]
  have h2 : frameIso x (pole d) = (-sideSign x) • x := by
    have h3 : pole d = (-sideSign x) • frameIso x x := by
      rw [frameIso_self hx, smul_smul, neg_mul_neg, sideSign_mul_self, one_smul]
    rw [h3, map_smul, frameIso_frameIso]
  have h4 : frameIso x (frameIso x y) = y := frameIso_frameIso x y
  rw [tanLift_apply, tanCoord, addZero_dropLast, map_sub, map_smul, h2, h4, h1, smul_smul]
  rw [mul_comm (frameIso x y (Fin.last d)), sub_add_cancel]

/-- The hemisphere around `x` as a graph over the unit ball of the tangent space. -/
private noncomputable def graphMap {d : ℕ} (x : Euc (d + 1)) (u : Euc d) : Euc (d + 1) :=
  tanLift x u + Real.sqrt (1 - ‖u‖ ^ 2) • x

/-- The unit sphere `S^d` is a smooth submanifold of `ℝ^(d+1)`. -/
theorem isSmoothSubmanifold_unitSphere (d : ℕ) : IsSmoothSubmanifold d (unitSphere d) := by
  intro x hx
  have hxn : ‖x‖ = 1 := by simpa [unitSphere] using hx
  have hxx : @inner ℝ _ _ x x = 1 := by rw [real_inner_self_eq_norm_sq, hxn, one_pow]
  have hφ : ∀ u, graphMap x u = tanLift x u + Real.sqrt (1 - ‖u‖ ^ 2) • x := fun u => rfl
  have htan : ∀ u, tanCoord x (graphMap x u) = u := fun u => by
    rw [hφ, tanCoord_add, tanCoord_smul, tanCoord_self hx, smul_zero, add_zero, tanCoord_tanLift]
  have hinner : ∀ u, @inner ℝ _ _ x (graphMap x u) = Real.sqrt (1 - ‖u‖ ^ 2) := fun u => by
    rw [hφ, inner_add_right, inner_tanLift hx, real_inner_smul_right, hxx, zero_add, mul_one]
  have hpos : ∀ u ∈ Metric.ball (0 : Euc d) 1, 0 < 1 - ‖u‖ ^ 2 := fun u hu => by
    have hu1 := mem_ball_zero_iff.mp hu
    nlinarith [norm_nonneg u]
  have hsmooth : ContDiffOn ℝ ∞ (graphMap x) (Metric.ball (0 : Euc d) 1) := by
    have h0 : ContDiffOn ℝ ∞ (fun u : Euc d => 1 - ‖u‖ ^ 2) (Metric.ball (0 : Euc d) 1) :=
      (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun u : Euc d => Real.sqrt (1 - ‖u‖ ^ 2)) (Metric.ball (0 : Euc d) 1) :=
      h0.sqrt fun u hu => (hpos u hu).ne'
    have h2 : ContDiffOn ℝ ∞ (fun u : Euc d => Real.sqrt (1 - ‖u‖ ^ 2) • x) (Metric.ball (0 : Euc d) 1) :=
      h1.smul (contDiffOn_const (c := x))
    exact (tanLift x).contDiff.contDiffOn.add h2
  refine ⟨Metric.ball 0 1, graphMap x, Metric.isOpen_ball, ⟨0, Metric.mem_ball_self one_pos, ?_⟩, hsmooth,
    fun u _ v _ huv => ?_, fun u hu => ?_, fun W hW hWo => ?_⟩
  · rw [hφ, map_zero, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, one_smul, zero_add]
  · rw [← htan u, ← htan v, huv]
  · have hd : DifferentiableAt ℝ (graphMap x) u :=
      (hsmooth.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun v => tanCoordL x (graphMap x v))
        ((tanCoordL x).comp (fderiv ℝ (graphMap x) u)) u :=
      (tanCoordL x).hasFDerivAt.comp u hd.hasFDerivAt
    have h2 : (fun v => tanCoordL x (graphMap x v)) = fun v => v := funext htan
    rw [h2] at h1
    have h3 := h1.unique (hasFDerivAt_id u)
    refine Function.LeftInverse.injective (g := tanCoordL x) fun v => ?_
    exact congrArg (fun L : Euc d →L[ℝ] Euc d => L v) h3
  · refine ⟨{y | 0 < @inner ℝ _ _ x y} ∩ tanCoordL x ⁻¹' W,
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter
        (hWo.preimage (tanCoordL x).continuous), ?_⟩
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu1 := hpos u (hW hu)
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ‖graphMap x u‖ ^ 2 = 1 := by
          rw [hφ, norm_add_sq_real, real_inner_smul_right, real_inner_comm, inner_tanLift hx, norm_smul,
            norm_tanLift, hxn, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one, Real.sq_sqrt hu1.le]
          ring
        have h2 : ‖graphMap x u‖ = 1 := by
          nlinarith [norm_nonneg (graphMap x u)]
        simpa [unitSphere] using h2
      · show 0 < @inner ℝ _ _ x (graphMap x u)
        rw [hinner]; exact Real.sqrt_pos.mpr hu1
      · show tanCoord x (graphMap x u) ∈ W
        rw [htan]; exact hu
    · rintro ⟨hy, hy0, hyW⟩
      have hy0' : 0 < @inner ℝ _ _ x y := hy0
      refine ⟨tanCoord x y, hyW, ?_⟩
      have h1 := norm_tanCoord_sq hx hy
      rw [hφ, h1, sub_sub_cancel, Real.sqrt_sq hy0'.le]
      exact tanLift_tanCoord_add hx y

/-- The unit sphere `S^d` is nonempty. -/
theorem unitSphere_nonempty (d : ℕ) : (unitSphere d).Nonempty := ⟨pole d, by simp [unitSphere, pole]⟩

/-- Orthogonal maps act transitively on the unit sphere. -/
theorem isExtrinsicallyHomogeneous_unitSphere (d : ℕ) : IsExtrinsicallyHomogeneous (unitSphere d) := by
  intro x hx y hy
  have him : ∀ U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1), U.toIsometryEquiv '' unitSphere d = unitSphere d := by
    intro U
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw1 : ‖w‖ = 1 := by simpa [unitSphere] using hw
      simpa [unitSphere] using hw1
    · intro hz
      refine ⟨U.symm z, ?_, U.apply_symm_apply z⟩
      have hz1 : ‖z‖ = 1 := by simpa [unitSphere] using hz
      simpa [unitSphere] using hz1
  by_cases hsign : sideSign x = sideSign y
  · let U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1) := (frameIso x).trans (frameIso y)
    refine ⟨U.toIsometryEquiv, him U, ?_⟩
    change frameIso y (frameIso x x) = y
    rw [frameIso_self hx, hsign, ← frameIso_self hy, frameIso_frameIso]
  · have hneg : sideSign x = -sideSign y := by
      unfold sideSign at hsign ⊢
      split_ifs at hsign ⊢ <;> first | exact absurd rfl hsign | norm_num
    let U : Euc (d + 1) ≃ₗᵢ[ℝ] Euc (d + 1) :=
      ((frameIso x).trans (LinearIsometryEquiv.neg ℝ)).trans (frameIso y)
    refine ⟨U.toIsometryEquiv, him U, ?_⟩
    change frameIso y (-(frameIso x x)) = y
    rw [frameIso_self hx, ← neg_smul, neg_neg, hneg, ← frameIso_self hy, frameIso_frameIso]

end SphericalCrystallization
