module
public import SingleControl.Sweep
public import SingleControl.FrontPassage
public import Boundary.ThinVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Matching the harmonic inlet field to the composed comparison velocity -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology ContDiff
variable {K K' Ω Γ A : Set Plane} {u v : Plane → ℝ} (Y : Extension.Flow K u)
    (Z : Extension.Flow K' v) {σ R : ℝ}
local notation "μ" => volume.restrict Ω


variable {D : Drift Ω} {F : Plane → ℝ} {z : ℝ → Scalar Ω} {e : ℝ → ℝ} {κ ε : ℝ}

theorem sweep_coarse (dom : Domain Ω Γ) (hf : Continuous F) :
    ∃ C ≥ 0, ∀ σ ∈ Icc (0:ℝ) 1, ∀ {κ D z e}, Passage dom Y F σ κ D z e →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ y ∂μ,
        ‖coupled dom Y σ z t y - sweep Y Z σ t y‖ ≤ C := by
  obtain ⟨M,hM,_,hm⟩ := max_incoming dom hf
  obtain ⟨C,hC,hc⟩ := dom.thin_velocity
  have hi := isCompact_Icc (a := (0:ℝ)) (b := 1)
  obtain ⟨N,hN⟩ := hi.exists_bound_of_continuousOn moment_continuous.continuousOn
  obtain ⟨L,hL⟩ := (hi.prod dom.bounded.isCompact_closure).exists_bound_of_continuousOn
    (vectorEquiv.continuous.comp (push_smooth Y Z).continuous).continuousOn
  refine ⟨C*(M*1+M)+|N| * |L|,by positivity,?_⟩
  intro σ hσ κ D z e h t ht
  obtain ⟨W,hw⟩ := h.path
  have hb := hm _ _ _ W h.positive hw h.zero t ht
  have hv := hc 1 M M zero_le_one hM hM (z t) hb (hb.mono fun _ h _ => h)
  have hp : P t ∈ Icc (0:ℝ) 1 := (forward ⟨t,ht⟩).property
  have hP : σ*P t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hσ.1 hp.1,(mul_le_of_le_one_right hσ.1 hp.2).trans hσ.2⟩
  filter_upwards [hv,ae_restrict_mem dom.isOpen.measurableSet] with y hy hyΩ
  rw [coupled,sweep,add_sub_add_left_eq_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,norm_mul,norm_pow,Real.norm_of_nonneg hσ.1]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans hy)
    (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hσ.1 hσ.2)).trans
      ((hN t ht).trans (le_abs_self _)))
      ((hL (σ*P t,y) ⟨hP,subset_closure hyΩ⟩).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _))

theorem sweep_precise (dom : Domain Ω Γ) :
    ∃ B ≥ 0, ∀ σ ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Ω,
      ∀ z : ℝ → Scalar Ω, ∀ ε : ℝ,
      dist (curlVelocity dom (z t) y) ((σ^2 * moment t) • vector (Z.Z y)) ≤ σ^2*ε →
      ‖coupled dom Y σ z t y - sweep Y Z σ t y‖ ≤ σ^3*ε+B*σ^4 := by
  obtain ⟨M,hM,hm⟩ := fourth Y Z dom.bounded.isCompact_closure
  let L := vectorEquiv.toContinuousLinearMap
  refine ⟨‖L‖*M,by positivity,?_⟩
  intro σ hσ t ht y hy z ε h
  have he := L.lipschitzWith.dist_le_mul ((σ^3*moment t) • Z.Z y)
    ((σ^3*moment t) • push Y Z (σ*P t) y)
  rw [map_smul,map_smul,dist_comm ((σ^3*moment t) • Z.Z y)] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left (hm y (subset_closure hy) t ht σ hσ)
    (by positivity))
  rw [coupled,sweep,add_sub_add_left_eq_sub,← dist_eq_norm]
  apply (dist_triangle _ ((σ^3*moment t) • vector (Z.Z y)) _).trans
  apply add_le_add
  · rw [show σ^3*moment t = σ*(σ^2*moment t) by ring,mul_smul,
      dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hσ.1,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left h hσ.1).trans_eq (by ring)
  · rw [mul_assoc]
    exact he'

end SingleControl.Reversal
