module
public import SingleControl.IdealEndpointDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stability of final free regularization after a short updating operation -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

abbrev FinishData (Ω : Set Plane) (T : ℝ) := Scalar Ω × Drive Ω T
abbrev FinishError (Ω : Set Plane) := Solenoidal Ω × ℝ

def FinalClose (dom : Domain Ω Γ) (b ε : ℝ)
    (p : FinishData Ω T × FinishError Ω) : Prop :=
  let s := min ((T-b)/2) |p.2.2|
  ∀ q, Gap 1 (T-b-s) (fun t => p.1.2 (b+(s+t))) (recover dom p.1.1 + p.2.1) q →
    ‖q-p.1.1‖ < ε

theorem final_near (dom : Domain Ω Γ) (hb : b ∈ Ico 0 T)
    (p : FinishData Ω T) (hp : Gap 1 (T-b) (fun t => p.2 (b+t)) (recover dom p.1) x)
    (he : ‖x-p.1‖ < ε) :
    (p,0) ∈ interior {r | FinalClose dom b ε r} := by
  obtain ⟨u,v,hv,hw⟩ := hp
  have hd := sub_pos.mpr hb.2
  have hi (F : Drive Ω T) := restart_force (Ico_subset_Icc_self hb) (Lp.memLp F)
  obtain ⟨C,hC,h⟩ := late_strong dom zero_lt_one hd u (hi p.2) hv
  let t (r : FinishData Ω T × FinishError Ω) := min ((T-b)/2) |r.2.2|
  have ht : Continuous t := continuous_const.min continuous_snd.snd.abs
  have ht' (r) : t r ∈ Icc 0 ((T-b)/2) :=
    ⟨le_min (half_pos hd).le (abs_nonneg _),min_le_left _ _⟩
  have hc : Continuous (fun r => u.U (t r)) := u.continuous.comp_continuous ht
    (fun r => ⟨(ht' r).1,(ht' r).2.trans (half_lt_self hd).le⟩)
  let y (r : FinishData Ω T × FinishError Ω) := recover dom r.1.1 + r.2.1
  have hy : Continuous y := ((recover dom).continuous.comp continuous_fst.fst).add continuous_snd.fst
  let H (r : FinishData Ω T × FinishError Ω) :=
    Real.sqrt (C * (‖(y r).val-u.U (t r)‖^2 + ‖r.1.2-p.2‖^2)) + ‖x-r.1.1‖
  have hH : Continuous H :=
    (continuous_const.mul (((hy.subtype_val.sub hc).norm.pow 2).add
      ((continuous_fst.snd.sub continuous_const).norm.pow 2))).sqrt.add
      (continuous_const.sub continuous_fst.fst).norm
  have hz : H (p,0) < ε := by simpa [H,y,t,min_eq_right (half_pos hd).le,u.initial] using he
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(hH.tendsto (p,0)).eventually (gt_mem_nhds hz)] with r hr
  intro q hq
  have hu := h (ht' r) (hi r.1.2) hq
  rw [hw] at hu
  have hv := (restart_cost (Ico_subset_Icc_self hb)
    ((Lp.memLp r.1.2).sub (Lp.memLp p.2))).trans_eq (force_difference r.1.2 p.2)
  have hh : ‖q-x‖ ≤ Real.sqrt (C * (‖(y r).val-u.U (t r)‖^2 + ‖r.1.2-p.2‖^2)) :=
    Real.le_sqrt_of_sq_le (hu.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hC))
  exact (norm_sub_le_norm_sub_add_norm_sub q x _).trans_lt
    ((add_le_add hh le_rfl).trans_lt hr)

end SingleControl.Injection
