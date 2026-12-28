module
public import SingleControl.IdealEndpointNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single final delay and a common velocity tolerance -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

variable {Q : Set (Scalar Ω)}

/-- The update starts at b. It may use time s, followed by free evolution
for the remaining T-b-s with the original translated body force. -/
def Finishes (dom : Domain Ω Γ) (b ζ ε : ℝ) (q : Scalar Ω) (F : Drive Ω T) : Prop :=
  ∀ y : Solenoidal Ω, ‖y-recover dom q‖ < ζ → ∀ s ∈ Ico 0 ζ,
    (∃ x, Gap 1 (T-b-s) (fun t => F (b+(s+t))) y x) ∧
    ∀ x, Gap 1 (T-b-s) (fun t => F (b+(s+t))) y x → ‖x-q‖ < ε

theorem terminal_delay (dom : Domain Ω Γ) (ha : 0 ≤ a) (hat : a < T)
    (hc : IsCompact Q) (hD : IsCompact D) (he : 0 < ε) :
    ∃ b ∈ Ioo a T, ∃ ζ ∈ Ioo 0 (T-b), ∀ q ∈ Q, ∀ F ∈ D, Finishes dom b ζ ε q F := by
  obtain ⟨b,hb,h⟩ := short_delay dom ha hat hc hD he
  have hb' : b ∈ Ico 0 T := ⟨ha.trans hb.1.le,hb.2⟩
  have hd := sub_pos.mpr hb.2
  let U := interior {r : FinishData Ω T × FinishError Ω | FinalClose dom b ε r}
  have hs : (Q ×ˢ D) ×ˢ ({0} : Set (FinishError Ω)) ⊆ U := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    change v = 0 at hv
    subst v
    obtain ⟨x,hx⟩ := gap_exists dom zero_lt_one hd
      (restart_force (Ico_subset_Icc_self hb') (Lp.memLp p.2)) (recover dom p.1)
    exact final_near dom hb' p hx (h _ hp.1 _ hp.2 _ hx)
  obtain ⟨_,V,_,hv,hq,hw,hU⟩ :=
    generalized_tube_lemma (hc.prod hD) isCompact_singleton isOpen_interior hs
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hw (mem_singleton _)))
  refine ⟨b,hb,min ρ ((T-b)/2),⟨lt_min hρ (half_pos hd),
    (min_le_right _ _).trans_lt (half_lt_self hd)⟩,?_⟩
  intro q hq' F hF y hy s hs
  have hi := restart_force (Ico_subset_Icc_self hb') (Lp.memLp F)
  have hs' := (lt_min_iff.mp hs.2).2.trans (half_lt_self hd)
  refine ⟨gap_exists dom zero_lt_one (sub_pos.mpr hs') (restart_force ⟨hs.1,hs'.le⟩ hi) y,?_⟩
  have hv' : (y-recover dom q,s) ∈ V := by
    apply hρ'
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact max_lt (lt_min_iff.mp hy).1 (lt_min_iff.mp hs.2).1
  have hi' := interior_subset (hU (mk_mem_prod (hq (mk_mem_prod hq' hF)) hv'))
  change FinalClose dom b ε ((q,F),(y-recover dom q,s)) at hi'
  simpa only [FinalClose,abs_of_nonneg hs.1,min_eq_right (lt_min_iff.mp hs.2).2.le,
    add_sub_cancel] using hi'

end SingleControl.Injection
