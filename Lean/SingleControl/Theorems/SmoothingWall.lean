module
public import SingleControl.Theorems.SmoothingDifference
public import SingleControl.Theorems.CalibrationEstimate
import Mathlib.Tactic.Positivity

/-! # Bounds at the start of the final free interval -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Smoothing
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {ν K T B D C L E R : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}

open SingleControl.Cone.Rough SingleControl.Calibration
open SingleControl.Pulse.Cartesian SingleControl.Pulse

variable {s M : ℝ} {l : VelocityInterpolation Ω K}
  {j : Reset.Drive Ω T} {g g' : Lp (H1 Ω) 2 (time T)}
  {u v : Cone.Rough.V Ω T} {W U Z Z' : ℝ → H Ω}


private theorem neutral_source {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Lp Y 2 (time T) →L[ℝ] Load Ω T) :
    Cone.Rough.source A 0 0 = 0 :=
  (congrArg₂ (· + ·) (body Ω T).map_zero A.map_zero).trans (add_zero _)

private theorem neutral_path (l : VelocityInterpolation Ω K) (ν : ℝ)
    (B : Cone.Rough.V Ω T →L[ℝ] Load Ω T) : Cone.Rough.WallPath l ν 0 B 0 0 0 0 := by
  have h := neutral_source (wallMap Ω T ν)
  have e := (congrArg₂ (· + ·) h B.map_zero).trans (add_zero _)
  exact (congrArg (fun F => Cone.Rough.Path l ν 0 0 F 0) e).mpr (path_zero l ν T)

theorem zero_with_drift (b : Solution l ν x Z j g v W) :
    Solution (T := T) l ν 0 Z 0 0 0 0 := by
  obtain ⟨_,L,A,hL,hA,_⟩ := b
  refine ⟨?_,L,A,hL,hA,?_⟩
  · filter_upwards [Lp.coeFn_zero (H1 Ω) 2 (time T)] with t ht
    rw [ht,Pi.zero_apply]
    intro u q _ _ _
    change ⟪(0 : H1 Ω),u⟫_ℝ = 0
    exact inner_zero_left _
  · exact neutral_path l ν A

theorem reference_bound (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (l : VelocityInterpolation Ω K) (hM : 0 ≤ M) (R : ℝ) :
    ∃ E ≥ 0, ∀ {x : H Ω} {j : Reset.Drive Ω T} {g : Lp (H1 Ω) 2 (time T)}
      {v : Cone.Rough.V Ω T} {W Z : ℝ → H Ω}, Solution l ν x Z j g v W →
      Velocity T M Z → ‖x‖ ≤ R → ‖j‖ ≤ R → ‖g‖ ≤ R → ∀ t ∈ Icc 0 T, ‖W t‖^2 ≤ E := by
  obtain ⟨C,hC,h⟩ := data_stability dom hν hT l M 0 hM
  refine ⟨(C*(R+R+R))^2,sq_nonneg _,?_⟩
  intro x j g v W Z b hb hx hj hg t ht
  have hd : VelocityDistance (T := T) Z Z 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (time T)] with r hr
    exact ae_of_all _ (fun y => by simp only [hr,Pi.zero_apply,sub_self,norm_zero,le_refl])
  have he := h b (zero_with_drift b) hb hb hd (by simp) (by simp) (by simp) t ht
  simp only [Pi.zero_apply,sub_zero,norm_zero,add_zero] at he
  exact pow_le_pow_left₀ (norm_nonneg _) ((le_add_of_nonneg_right (norm_nonneg v)).trans
    (he.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx hj) hg) hC.le))) 2

theorem force_cost (hs : 0 ≤ s) (hst : s ≤ T) (hj : ‖j‖ ≤ R) :
    Reset.cost (fun t => j (s+t)) 0 (T-s) ≤ R^2 := by
  rw [cost_shift _ s (sub_nonneg.mpr hst),add_zero,add_sub_cancel]
  refine (cost_mono (Ioo_subset_Ioo_left hs) (Lp.memLp j)).trans ?_
  rw [Reset.cost,restrict_Ioo_eq_restrict_Icc,← Lp.norm_sq_eq_integral_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hj 2

end SingleControl.Theorems.Smoothing
