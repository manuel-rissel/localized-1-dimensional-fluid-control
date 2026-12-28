module
public import Boundary.Statement
public import Boundary.Conformal
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Exterior tangent discs

Near a regular boundary point the linear part of the defining function
is bounded above on the domain by a quadratic error. A small disc centred
on the outward normal lies on the opposite side of this quadratic bound.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Filter Metric Spatial HalfPlane InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

/-- Apply the mean value inequality on the closed ball of radius `‖z - x‖`.
The Lipschitz bound for the derivative gives the second power of the radius. -/
private theorem quadratic_bound {f : ℂ → ℝ} {x : ℂ} (hf : ContDiff ℝ ∞ f)
    (hx : f x = 0) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 x, f z ≤ 0 → z ≠ x → fderiv ℝ f x (z - x) < C * ‖z - x‖ ^ 2 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨C, U, hU, hL⟩ := (hd.contDiffAt (x := x)).exists_lipschitzOnWith
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨C+1, ?_⟩
  filter_upwards [ball_mem_nhds x hr] with z hz hz' hne
  have hzx : ‖z - x‖ < r := by rwa [mem_ball, dist_eq_norm] at hz
  have hbound (u : ℂ) (hu : u ∈ closedBall x ‖z - x‖) :
      ‖fderiv ℝ f u - fderiv ℝ f x‖ ≤ C * ‖z - x‖ := by
    apply (hL.norm_sub_le (hB (closedBall_subset_ball hzx hu)) (mem_of_mem_nhds hU)).trans
    exact mul_le_mul_of_nonneg_left (by rwa [mem_closedBall, dist_eq_norm] at hu) C.coe_nonneg
  have ht := (convex_closedBall x ‖z - x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun u _ ↦ hf.differentiable (by simp) u) hbound
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  rw [Real.norm_eq_abs, hx, sub_zero, mul_assoc, ← sq] at ht
  linarith [(abs_le.mp ht).1, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]

/-- A tangent disc excludes all points of the prescribed set.
The non-strict sign permits the inclusion of other boundary points. -/
theorem tangent_disc {S : Set ℂ} {x : ℂ} {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hx : f x = 0) (hn : fderiv ℝ f x ≠ 0)
    (hS : ∀ᶠ z in 𝓝 x, z ∈ S → f z ≤ 0 ∧ z ≠ x) :
    ∃ b : ℂ, 0 < ‖x - b‖ ∧ ∀ z ∈ S, ‖x - b‖ < ‖z - b‖ := by
  obtain ⟨C, hC⟩ := quadratic_bound hf hx
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (hS.and hC)
  let n := (toDual ℝ ℂ).symm (fderiv ℝ f x)
  have hn' : n ≠ 0 := (map_ne_zero_iff _ (toDual ℝ ℂ).symm.injective).mpr hn
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), 2 * ‖a • n‖ < r ∧ 2 * a * C < 1 := by
    have h₁ : Continuous (fun a : ℝ ↦ 2 * ‖a • n‖) := by fun_prop
    have h₂ : Continuous (fun a : ℝ ↦ 2 * a * C) := by fun_prop
    exact (h₁.continuousWithinAt.eventually (eventually_lt_nhds (by simpa using hr))).and
      (h₂.continuousWithinAt.eventually (eventually_lt_nhds (by simp)))
  obtain ⟨a, ⟨ha, ha'⟩, ha₀⟩ := (hs.and self_mem_nhdsWithin).exists
  have ha₀ : 0 < a := ha₀
  refine ⟨x + a • n, ?_⟩
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  refine ⟨norm_pos_iff.mpr (smul_ne_zero ha₀.ne' hn'), ?_⟩
  intro z hz
  by_contra! h
  have hnear : z ∈ ball x r := by
    rw [mem_ball, dist_eq_norm]
    have he := norm_sub_le_norm_sub_add_norm_sub z (x + a • n) x
    rw [add_sub_cancel_left] at he
    linarith
  obtain ⟨hnp, hne⟩ := (hB hnear).1 hz
  have ht := (hB hnear).2 hnp hne
  have hlt : 2 * a * fderiv ℝ f x (z - x) < ‖z - x‖ ^ 2 := by
    apply (mul_lt_mul_of_pos_left ht (show 0 < 2 * a by positivity)).trans_le
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) ha'.le
  rw [sub_add_eq_sub_sub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm n, toDual_symm_apply] at h
  linarith

/-- A change from product coordinates to the complex plane preserves regularity. -/
theorem defining_derivative_ne_zero {ρ : Plane → ℝ} {y : Plane}
    (hρ : ContDiff ℝ ∞ ρ) (hn : gradient ρ y ≠ 0) :
    fderiv ℝ (ρ ∘ plane) (plane.symm y) ≠ 0 := by
  intro he
  rw [((hρ.differentiable (by simp) _).hasFDerivAt.comp (plane.symm y)
    plane.hasFDerivAt).fderiv, plane.apply_symm_apply] at he
  have hz (v : Plane) : fderiv ℝ ρ y v = 0 := by
    simpa using DFunLike.congr_fun he (plane.symm v)
  exact hn (by simp [Spatial.gradient, hz])

/-- A smooth defining function yields a Euclidean exterior disc tangent at `y`. -/
theorem Domain.exteriorBall {Ω Γ : Set Plane} (h : Domain Ω Γ) {y : Plane}
    (hy : y ∈ frontier Ω) :
    ∃ b : ℂ, 0 < ‖plane.symm y - b‖ ∧ ∀ w ∈ Ω, ‖plane.symm y - b‖ < ‖plane.symm w - b‖ := by
  obtain ⟨ρ, hρ, hy₀, hn, hΩ⟩ := h.smooth y hy
  have hd := defining_derivative_ne_zero hρ hn
  have hw : ∀ᶠ z in 𝓝 (plane.symm y), z ∈ plane ⁻¹' Ω →
      (ρ ∘ plane) z ≤ 0 ∧ z ≠ plane.symm y := by
    have ht : Tendsto plane (𝓝 (plane.symm y)) (𝓝 y) :=
      by simpa using (plane.continuous.continuousAt (x := plane.symm y)).tendsto
    filter_upwards [ht.eventually hΩ] with z hz hm
    refine ⟨(hz.mp hm).le, ?_⟩
    intro he
    simpa [he, hy₀] using hz.mp hm
  obtain ⟨b, hb, hs⟩ := tangent_disc (hρ.comp plane.contDiff) (by simpa using hy₀) hd hw
  exact ⟨b, hb, fun w hw ↦ hs (plane.symm w) (by simpa using hw)⟩

end LocalizedBoundary
