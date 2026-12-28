module
public import SingleControl.FrontDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A common strip bound independent of the regularization at zero speed -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ A U : Set Plane} {ρ a b u F : Plane → ℝ}

theorem depth_strip (dom : Domain Ω Γ) (h : Injection.Depth Ω ρ)
    (ho : IsOpen U) (hu : frontier Ω ∩ U ⊆ A) (ha : closure Ω ∩ tsupport a ⊆ U) :
    ∃ k > 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, Confined Ω A a (-ρ) σ (k*σ) := by
  let V := fun x => vectorEquiv.symm (-gradient ρ x)
  have hv : Continuous V := vectorEquiv.symm.continuous.comp (continuous_gradient h.smooth).neg
  obtain ⟨M,hm⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨2 * |M| + 1,by positivity,confinement (d := -ρ) dom h.smooth.neg
    (fun x hx => neg_pos.mpr (h.interior x hx)) hv ?_ ho hu ha ?_⟩
  · rintro x ⟨hx,_⟩
    rw [fderiv_neg,neg_apply,← Planar.WallData.gradient_pair]
    have he : vector (V x) = -gradient ρ x := vectorEquiv.apply_symm_apply _
    rw [he,inner_neg_left,neg_neg,real_inner_self_eq_norm_sq,h.normal x hx,one_pow]
  · intro x hx
    linarith only [(hm x (subset_closure hx)).trans (le_abs_self M)]

theorem regular_strip (dom : Domain Ω Γ) (h : Injection.Depth Ω ρ)
    (ho : IsOpen U) (hu : frontier Ω ∩ U ⊆ A) (ha : closure Ω ∩ tsupport a ⊆ U)
    (hs : Continuous u) :
    ∃ k > 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ F b η, Regularizes Ω F u b η →
      Confined Ω A a (delay ρ b) σ (k*σ) := by
  obtain ⟨c,hc,hs'⟩ := depth_strip dom h ho hu ha
  obtain ⟨M,hm⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    ((hs.pow 2).add continuous_const (g := fun _ => (1:ℝ))).continuousOn
  let R := |M| + 1
  have hR : 0 < R := by unfold R; positivity
  have ht : Tendsto (fun σ : ℝ => R*σ) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,(eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).mono fun _ hx => mul_pos hR hx⟩
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).const_mul R
  refine ⟨c*R,mul_pos hc hR,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually hs'] with σ hσ hconf
  intro F b η hb x hx hx'
  rw [mul_assoc] at hx'
  refine (hconf x hx hx').imp_right fun hn => ?_
  have hbx : b x ≤ R := by
    apply (hb.2.1 x).2.2.trans
    have he : |u x ^ 2 + 1| ≤ M := hm x (subset_closure hx)
    exact ((le_abs_self _).trans (he.trans (le_abs_self _))).trans (le_add_of_nonneg_right zero_le_one)
  rw [delay,← div_eq_mul_inv,lt_div_iff₀ (hb.2.1 x).1,mul_comm]
  exact (mul_le_mul_of_nonneg_right hbx (le_of_lt hσ)).trans_lt hn

end SingleControl.Reversal
