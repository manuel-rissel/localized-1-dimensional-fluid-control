module
public import SingleControl.CalibrationAnswer
public import SingleControl.ResetEvolutionStability
import Mathlib.Tactic.Positivity

/-! # Quantitative smoothing on the common final free interval -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {K ν T s : ℝ} {l : VelocityInterpolation Ω K}
  {j : Reset.Drive Ω T} {v : Cone.Rough.V Ω T} {W : ℝ → H Ω}

private theorem restart_strong (dom : Domain Ω Γ) (hs : 0 ≤ s) (hT : s < T)
    (q : FinalBalance l s j v W) :
    ∃ p : EnergyVelocity Ω 1 (T-s) (W s) (fun r => j (s+r)),
      val Ω (strongValue Ω (W T)) = p.U (T-s) ∧ val Ω (strongValue Ω (W T)) = W T := by
  obtain ⟨p,hp,_⟩ := q.restart dom hs (left_mem_Icc.mpr hT.le)
  have hf := ((Lp.memLp j).mono_measure (Measure.restrict_mono_set _
    (Icc_subset_Icc hs le_rfl))).comp_measurePreserving (EnergyVelocity.restart_measure s T)
  have he : p.U (T-s) = W T := by simp only [hp,add_sub_cancel]
  have hv := p.strong_value dom (dom.strong_evolution zero_lt_one) hf (T-s)
    ⟨sub_pos.mpr hT,le_rfl⟩
  rw [he] at hv
  exact ⟨p,hv.trans he.symm,hv⟩

private theorem inverse_curl_le (dom : Domain Ω Γ) (x y : X Ω) :
    ‖x-y‖ ≤ ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖ *
      ‖curl Ω x - curl Ω y‖ := by
  have h := (reconstruction dom.curl_bijective).toContinuousLinearMap.le_opNorm
    (curl Ω x - curl Ω y)
  change ‖reconstruction dom.curl_bijective (curl Ω x - curl Ω y)‖ ≤ _ at h
  rw [map_sub,reconstruction_curl,reconstruction_curl] at h
  exact h

/-- The Lipschitz constant depends on one reference evolution and the
fixed delay. All perturbations have the same body force on that delay. -/
theorem calibration_free_lipschitz (dom : Domain Ω Γ) (hs : 0 ≤ s) (hT : s < T)
    (q : FinalBalance l s j v W) :
    ∃ C ≥ 0, ∀ {u : Cone.Rough.V Ω T} {U : ℝ → H Ω}, FinalBalance l s j u U →
      val Ω (strongValue Ω (U T)) = U T ∧ val Ω (strongValue Ω (W T)) = W T ∧
      ‖strongValue Ω (U T)-strongValue Ω (W T)‖ ≤ C * ‖U s-W s‖ ∧
      ‖Mesh.vorticity Ω U T-Mesh.vorticity Ω W T‖ ≤ C * ‖U s-W s‖ := by
  obtain ⟨p,hp,hW⟩ := restart_strong dom hs hT q
  have hf : MemLp (fun r => j (s+r)) 2 (time (T-s)) :=
    ((Lp.memLp j).mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc hs le_rfl))).comp_measurePreserving (EnergyVelocity.restart_measure s T)
  obtain ⟨D,hD,hd⟩ := Reset.strong_endpoint p dom zero_lt_one (sub_pos.mpr hT) hf
  let R := ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖
  have hR : 0 ≤ R := norm_nonneg (reconstruction dom.curl_bijective).toContinuousLinearMap
  refine ⟨max R 1 * √D,by positivity,?_⟩
  intro u U a
  obtain ⟨r,hr,hU⟩ := restart_strong dom hs hT a
  have he : ‖Mesh.vorticity Ω U T-Mesh.vorticity Ω W T‖ ≤ √D * ‖U s-W s‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hD]
    simpa only [Mesh.vorticity,Reset.penalty,sub_self,Reset.cost,Pi.zero_apply,norm_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero,add_zero]
      using! hd hf r _ _ hr hp
  rw [mul_assoc]
  refine ⟨hU,hW,(inverse_curl_le dom _ _).trans
    (mul_le_mul (le_max_left _ _) he (norm_nonneg _) (le_trans hR (le_max_left _ _))),?_⟩
  exact he.trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

end SingleControl.Calibration
