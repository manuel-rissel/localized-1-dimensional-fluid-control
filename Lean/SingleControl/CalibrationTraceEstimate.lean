module
public import SingleControl.CalibrationLine
public import SingleControl.ConeFrameFunctional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Integrating the normal trace estimate on the full period -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

theorem squareJet_integral (h : Domain Ω Γ) (hu : ContDiff ℝ ∞ u)
    (he : ⇑(j.val 0) =ᵐ[volume.restrict Ω] u) :
    (∫ x in Ω, squareJet u x) = ‖j‖^2 := by
  let p (i : Fin 3) (x : Plane) := ‖j.val i x‖^2
  have hp (i : Fin 3) : IntegrableOn (p i) Ω :=
    (Lp.memLp (j.val i)).integrable_norm_pow (by norm_num)
  calc
    _ = ∫ x in Ω, (p 0 + p 1 + p 2) x := by
      refine integral_congr_ae ?_
      filter_upwards [he,derivative_ae h hu he 0,derivative_ae h hu he 1] with x h₀ h₁ h₂
      change j.val 1 x = _ at h₁
      change j.val 2 x = _ at h₂
      simp only [Pi.add_apply,p,h₀,h₁,h₂,squareJet]
    _ = _ := by
      rw [integral_add' ((hp 0).add (hp 1)) (hp 2),integral_add' (hp 0) (hp 1)]
      change _ = ‖j.val‖^2
      rw [norm_jet_sq]
      simp only [Lp.norm_sq_eq_integral_norm_sq,p]

private lemma line_integrable {g : Plane → ℝ} (hg : Continuous g) :
    IntegrableOn (fun s => ∫ d in Ioo (0:ℝ) δ, f.J s d * g (f.chart s d)) (Ico 0 L) := by
  let H := fun (s d : ℝ) => f.J s d * g (f.chart s d)
  have hc : Continuous (Function.uncurry H) := by
    unfold Function.uncurry H Frame.J Frame.chart
    fun_prop
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict (Ico (0:ℝ) L)).prod (volume.restrict (Ioo (0:ℝ) δ))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
  exact hi.integral_prod_left

theorem trace_estimate (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    {j : H1 (interior A)} (hu : ContDiff ℝ ∞ u)
    (he : ⇑(j.val 0) =ᵐ[volume.restrict (interior A)] u) :
    (∫ s in Ico (0:ℝ) L, ‖u (f.point s)‖^2) ≤ 6/δ*‖j‖^2 := by
  have hi : IntegrableOn (squareJet u) A := (squareJet_cont hu).continuousOn.integrableOn_compact tube.compact
  have hs : f.map '' strip L δ ⊆ interior A := by rw [tube.part]; exact subset_union_left
  have hc : Continuous (fun s => ‖u (f.point s)‖^2) := by fun_prop
  have hh := setIntegral_mono_set (hi.mono_set interior_subset)
    (Eventually.of_forall (squareJet_nn u)) (Eventually.of_forall fun _ => @hs _)
  rw [tube.volume_formula _ hi,squareJet_integral h hu he] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀' tube.depth,← integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : 0 ≤ (6:ℝ)))
  rw [← integral_const_mul]
  exact setIntegral_mono_on ((hc.integrableOn_Icc.mono_set Ico_subset_Icc_self).const_mul _)
    ((line_integrable (squareJet_cont hu)).const_mul _) measurableSet_Ico
    fun s _ => line_trace tube hu s

end SingleControl.Calibration
