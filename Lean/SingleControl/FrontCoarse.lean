module
public import SingleControl.FrontDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The global speed bound for a forward passage -/
@[expose] public section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ : Set Plane} {m F : Plane → ℝ} (Y : Extension.Flow K m)
local notation "μ" => volume.restrict Ω

theorem coarse (dom : Domain Ω Γ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ L ≥ 0, ∀ σ ∈ Ioc (0:ℝ) 1, ∀ (D : Drift Ω) (z : ℝ → Scalar Ω) (e : ℝ → ℝ),
      (∀ s ∈ Icc (0:ℝ) 1, ∀ᵐ x ∂μ, |z s x| ≤ M) →
      NearDrift D (coupled dom Y σ z) e 1 1 →
      (∀ s ∈ Icc (0:ℝ) 1, accumulated e s ≤ σ^2) →
      ∃ e' : ℝ → ℝ, NearDrift D 0 e' 1 1 ∧
        ∀ s ∈ Icc (0:ℝ) 1, accumulated e' s ≤ L*σ := by
  obtain ⟨B,hB,_,hb⟩ := profile_bound
  obtain ⟨N,hn⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (vectorEquiv.continuous.comp Y.smooth.continuous).continuousOn
  obtain ⟨C,hC,hc⟩ := dom.thin_velocity
  let R := B * |N| + C*M
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨1 + R,by positivity,?_⟩
  intro σ hσ D z e hz hd he
  have hp := hσ.1
  have hq := mul_nonneg hp.le hR
  refine ⟨fun t => e t + σ * R,relax hd hq ?_,?_⟩
  · intro t ht
    have hu := hc 0 M M le_rfl hM hM (z t) (hz _ ht)
      ((hz _ ht).mono fun x hx _ => hx)
    rw [mul_zero,zero_add] at hu
    filter_upwards [hu,ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
    simp only [Pi.zero_apply,sub_zero,coupled,base,← smul_add,norm_smul,Real.norm_of_nonneg hp.le]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul (hb t ht)
      ((hn x (subset_closure hx')).trans (le_abs_self _)) (norm_nonneg _) hB.le) hx
  · intro s hs
    exact (accumulated_add hd.1 hq hs).trans (by
      linarith only [he s hs,pow_le_of_le_one hσ.1.le hσ.2 (by decide : (2:ℕ) ≠ 0)])

end SingleControl.Reversal
