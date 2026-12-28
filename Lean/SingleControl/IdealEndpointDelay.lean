module
public import SingleControl.IdealEndpointIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the final free delay uniformly for compact targets and forces -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

variable {Q : Set (Scalar Ω)}

theorem short_delay (dom : Domain Ω Γ) (ha : 0 ≤ a) (hat : a < T)
    (hc : IsCompact Q) (hD : IsCompact D) (he : 0 < ε) :
    ∃ b ∈ Ioo a T, ∀ q ∈ Q, ∀ F ∈ D, ∀ x,
      Gap 1 (T-b) (fun t => F (b+t)) (recover dom q) x → ‖x-q‖ < ε := by
  obtain ⟨B,_,hB⟩ := weak_poisson_compact dom.isOpen dom.bounded
  obtain ⟨θ,hθ,hclose⟩ := compact_increment dom hB hc he
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := M^2 + ε^2/8
  obtain ⟨C,hC,hflux⟩ := flux_control dom zero_lt_one (by unfold R; positivity : 0 ≤ R)
  obtain ⟨d,hd,hdt,htail⟩ := compact_drive_tail (ha.trans_lt hat) hD
    (by positivity : 0 < ε^2/8)
  let g (s : ℝ) := s * (C * (s+R/1+R*1))
  have hg : Continuous g := continuous_id.mul (continuous_const.mul
    ((continuous_id.add continuous_const).add continuous_const))
  have hg' : g 0 < θ^2 := by simpa [g] using sq_pos_of_pos hθ
  have ht : ∀ᶠ s : ℝ in 𝓝[>] 0, g s < θ^2 :=
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hg')
  obtain ⟨s,hs,hs'⟩ := (ht.and (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (lt_min hd (sub_pos.mpr hat))))).exists
  have hb : T-s ∈ Ioo a T := ⟨lt_sub_comm.mp ((lt_min_iff.mp hs'.2).2),sub_lt_self _ hs'.1⟩
  refine ⟨T-s,hb,?_⟩
  rw [sub_sub_cancel]
  intro q hq F hF x hx
  have hi := Planar.Interior.Passage.shift_force (ha.trans hb.1.le) hb.2.le le_rfl (Lp.memLp F)
  rw [sub_sub_cancel] at hi
  have hj : cost (fun t => F (T-s+t)) 0 s ≤ ε^2/8 := by
    rw [cost_shift _ _ hs'.1.le,add_zero,sub_add_cancel]
    have hm := (Lp.memLp F).mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc_left (sub_nonneg.mpr hdt)))
    exact (cost_mono (Ioo_subset_Ioo (sub_le_sub_left (lt_min_iff.mp hs'.2).1.le T) le_rfl)
      hm).trans (htail F hF)
  obtain ⟨p,hp⟩ := Gap.step dom zero_lt_one hs'.1 hi hx
  have hbudget : ‖q‖^2 + (1:ℝ)⁻¹ * cost (fun t => F (T-s+t)) 0 s ≤ R := by
    rw [inv_one,one_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hM q hq) 2) hj
  have hq' := p.control dom zero_lt_one hi (right_mem_Icc.mpr hs'.1.le)
  rw [hp,inv_one,one_mul] at hq'
  apply hclose q hq x (hq'.trans (add_le_add le_rfl hj))
  have hh := p.deviation dom zero_lt_one hs'.1 hB hi hbudget hC hflux (right_mem_Icc.mpr hs'.1.le)
  rw [hp,p.initial hs'.1] at hh
  exact le_of_sq_le_sq (hh.trans hs.le) hθ.le

end SingleControl.Injection
