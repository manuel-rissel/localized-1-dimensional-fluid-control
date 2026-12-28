module
public import SingleControl.FrontPassage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The quadratic integrated drift error of a forward passage -/
@[expose] public section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ A : Set Plane} {m F : Plane → ℝ} {Y : Extension.Flow K m}
    {D : Drift Ω} {e : ℝ → ℝ} {z : ℝ → Scalar Ω} {σ κ M k : ℝ}
local notation "μ" => volume.restrict Ω

theorem refined (dom : Domain Ω Γ) (hA : A ⊆ frontier Ω) (hne : A.Nonempty)
    (hk : 0 < k) (hM : 0 ≤ M) :
    ∃ R ≥ 0, ∀ {σ : ℝ}, σ ∈ Ioc (0:ℝ) 1 →
      ∀ {κ D z e}, Passage dom Y F σ κ D z e →
      (∀ s ∈ Icc (0:ℝ) 1, (∀ᵐ x ∂μ, |z s x| ≤ M) ∧
        (∀ᵐ x ∂μ, k*σ < infDist x A →
          |z s x| ≤ σ^3 ∧ σ/κ * |z s x| ≤ 2*M*κ/σ^3)) →
      ∃ e' : ℝ → ℝ, NearDrift D (base Y σ) e' 1 1 ∧
        ∀ s ∈ Icc (0:ℝ) 1, accumulated e' s ≤ R*σ^2 := by
  obtain ⟨C,hC,hc⟩ := dom.thin_velocity
  let L := C*(M*k+1)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨1+L,by positivity,?_⟩
  intro σ hσ κ D z e h hb
  have hp := hσ.1
  have hq : 0 ≤ L*σ^2 := by positivity
  refine ⟨fun t => e t + L*σ^2,relax h.drift hq ?_,?_⟩
  · intro t ht
    obtain ⟨hi,he⟩ := hb _ ht
    have hm := hc (k*σ) M σ (by positivity) hM hp.le (z t) hi (by
      filter_upwards [he] with x hx
      intro hx'
      exact (hx (hx'.trans_le (infDist_le_infDist_of_subset hA hne))).1.trans
        (pow_le_of_le_one hp.le hσ.2 (by decide)))
    filter_upwards [hm] with x hx
    rw [coupled,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left hx hp.le).trans_eq (by unfold L; ring)
  · intro s hs
    have hh : σ^4 ≤ σ^2 := by
      simpa only [← pow_mul] using pow_le_of_le_one (sq_nonneg σ)
        (pow_le_one₀ hp.le hσ.2) (by decide : (2:ℕ) ≠ 0)
    exact (accumulated_add h.drift.1 hq hs).trans (by linarith only [h.error s hs,hh])

end SingleControl.Reversal
