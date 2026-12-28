module
public import SingleControl.FrontCoarse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closing the speed bound with the thin-strip estimate -/
@[expose] public section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ A : Set Plane} {m F : Plane → ℝ} {Y : Extension.Flow K m}
    {D : Drift Ω} {e : ℝ → ℝ} {z : ℝ → Scalar Ω} {σ κ : ℝ}
local notation "μ" => volume.restrict Ω

/-- The injected component in the drift of the total vorticity.
The last bound concerns only the velocity of the old and forced components. -/
structure Passage (dom : Domain Ω Γ) (Y : Extension.Flow K m) (F : Plane → ℝ)
    (σ κ : ℝ) (D : Drift Ω) (z : ℝ → Scalar Ω) (e : ℝ → ℝ) : Prop where
  positive : 0 < κ
  small : κ ≤ σ^4
  path : ∃ W, WallPath κ 1 D z W (incoming F)
  zero : z 0 = 0
  drift : NearDrift D (coupled dom Y σ z) e 1 1
  error : ∀ s ∈ Icc (0:ℝ) 1, accumulated e s ≤ σ^4

theorem leakage (dom : Domain Ω Γ) (Y : Extension.Flow K m)
    (hc : Continuous F) (hf : ∀ y ∈ frontier Ω, F y ≠ 0 → y ∈ A) :
    ∃ k₀ > 0, ∃ M ≥ 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ∀ {κ D z e}, Passage dom Y F σ κ D z e →
        ∀ s ∈ Icc (0:ℝ) 1,
        (∀ᵐ x ∂μ, |z s x| ≤ M) ∧
        (∀ᵐ x ∂μ, k₀*σ < infDist x A →
          |z s x| ≤ σ^3 ∧ σ/κ * |z s x| ≤ 2*M*κ/σ^3) := by
  obtain ⟨M,hM,hm,hz⟩ := max_incoming dom hc
  obtain ⟨L,hL,hl⟩ := coarse Y dom hM
  let k := (L+2)/contraction
  have hp := contraction_pos
  have he : contraction*k = L+2 := mul_div_cancel₀ _ hp.ne'
  have ht : Tendsto (fun σ : ℝ => 2*M*σ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).const_mul (2*M)
  refine ⟨k,by unfold k; positivity,M,hM,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,ht.eventually (gt_mem_nhds zero_lt_one)]
    with σ hσ hsmall
  intro κ D z e h s hs
  obtain ⟨W,hw⟩ := h.path
  have hb := hz κ D z W h.positive hw h.zero
  have hq : σ ^ 4 ≤ σ ^ 2 := by
    simpa only [← pow_mul] using pow_le_of_le_one (sq_nonneg σ)
      (pow_le_one₀ hσ.1.le hσ.2.le) (by decide : (2:ℕ) ≠ 0)
  obtain ⟨r,hr,hR⟩ := hl σ (Ioo_subset_Ioc_self hσ) D z e hb h.drift
    (fun t ht => (h.error t ht).trans hq)
  have hbudget : accumulated r s ≤ contraction*(k*σ) := by
    rw [← mul_assoc,he]
    exact (hR _ hs).trans (mul_le_mul_of_nonneg_right (by linarith) hσ.1.le)
  have htail := strong_tail dom hf hM hm h.positive hw h.zero hr hs
    (by rw [he]; linarith : 2 ≤ contraction*k) hbudget (Ioo_subset_Ioc_self hσ) h.small
  exact ⟨hb _ hs,htail.mono fun x hx hdist =>
    ⟨(hx hdist).1.trans (tail_cube hM hσ.1 hsmall.le h.positive h.small),(hx hdist).2⟩⟩

end SingleControl.Reversal
