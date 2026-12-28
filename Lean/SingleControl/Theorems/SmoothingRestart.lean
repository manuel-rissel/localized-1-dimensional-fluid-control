module
public import SingleControl.Theorems.SmoothingCurl
import Mathlib.Tactic.Positivity

/-! # Transferring enstrophy control from the midpoint to the terminal half -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Smoothing
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {ν K T B D C L E R : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "J" => Ioo (T/2) T


theorem shifted_four {s : ℝ} (hs : s ≤ T)
    {a : EnergyVelocity Ω ν T x F}
    {b : EnergyVelocity Ω ν (T-s) (a.U s) (fun t => F (s+t))}
    (hw : b.w = fun t => a.w (s+t)) (p : CurlPath b) :
    (∫ t in Ioo s T, (reference a t)^2) =
      ∫ t in Icc 0 (T-s), (scalarFour (p.z t))^4 := by
  calc
    _ = ∫ t in Icc 0 (T-s), (reference a (s+t))^2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs)]
      have he := intervalIntegral.integral_comp_add_left
        (fun r => (reference a r)^2) (a := (0:ℝ)) (b := T-s) s
      rw [he,add_zero,add_sub_cancel,intervalIntegral.integral_of_le hs,integral_Ioc_eq_integral_Ioo]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [p.agrees] with t ht
      rw [ht,hw,reference,← pow_mul]

theorem budget_at (dom : Domain Ω Γ) (hν : 0 < ν)
    {s : ℝ} (hs : 0 < s) (hst : s ≤ T)
    (hf : MemLp F 2 τ) (hx : ‖x‖^2 ≤ E) (hr : cost F 0 T ≤ R)
    (a : EnergyVelocity Ω ν T x F) {z : X Ω} (hz : val Ω z = a.U s) :
    ‖curl Ω z‖^2 ≤ ((E + ν⁻¹ * Reset.curlConstant dom ^ 2 * R)/ν)/s + ν⁻¹ * R := by
  obtain ⟨b,hb,_⟩ := a.restrict_time hst
  have hf' := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hst))
  have hq : cost F 0 s ≤ R := (cost_mono (Ioo_subset_Ioo_right hst) hf).trans hr
  refine (delayed_bound dom hν hs hf' b z (by rw [hb,hz])).trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add hx
        (mul_le_mul_of_nonneg_left hq (by positivity))) hν.le) hs.le
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem delayed_four (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (hE : 0 ≤ E) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {x : H Ω} {F : ℝ → H Ω}, MemLp F 2 τ → ‖x‖^2 ≤ E → cost F 0 T ≤ R →
      ∀ a : EnergyVelocity Ω ν T x F, (∫ t in J, (reference a t)^2) ≤ C := by
  let s := T/2
  have hs := half_pos hT
  have hst := half_lt_self hT
  let B := ((E + ν⁻¹ * Reset.curlConstant dom ^ 2 * R)/ν)/s + ν⁻¹*R + ν⁻¹*R
  have hB : 0 ≤ B := by unfold B s; positivity
  refine ⟨ladyConstant^2*B*(B/ν),by positivity,?_⟩
  intro x F hf hx hr a
  have hz := a.strong_value dom (dom.strong_evolution hν) hf s ⟨hs,hst.le⟩
  obtain ⟨b,_,hw,⟨p⟩⟩ := a.after dom (dom.strong_evolution hν) hf (s := s)
    ⟨hs.le,hst⟩ _ hz
  rw [shifted_four hst.le hw p]
  have hf' : MemLp (fun t => F (s+t)) 2 (volume.restrict (Icc 0 (T-s))) :=
    (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left hs.le))).comp_measurePreserving
      (EnergyVelocity.restart_measure s T)
  have hr' : cost (fun t => F (s+t)) 0 (T-s) ≤ R := by
    rw [cost_shift F s (sub_nonneg.mpr hst.le),add_zero,add_sub_cancel]
    exact (cost_mono (Ioo_subset_Ioo_left hs.le) hf).trans hr
  rw [cost,restrict_Ioo_eq_restrict_Icc] at hr'
  exact strong_four dom hν (sub_pos.mpr hst) hf' hr' hB
    (add_le_add_left (budget_at dom hν hs hst.le hf hx hr a hz) _) p hz

end SingleControl.Theorems.Smoothing
