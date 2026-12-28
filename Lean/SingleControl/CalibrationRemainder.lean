module
public import SingleControl.CalibrationSigned
public import SingleControl.PulseFixedEstimate
public import SingleControl.PulseLedger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Reconstruction on a finite mesh with jumps -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 750000

variable {Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C Δ : ℝ}

variable {dom : Domain Ω Γ} {Q : ι → ℝ → Scalar Ω}
  {L R : ι → ℝ → H Ω} {U : ℝ → H Ω} {d : ι → H Ω}
  {D : ℝ → X Ω →L[ℝ] ℝ} {t : ℝ} {u : ℝ → X Ω}
  {old moved incoming : ι → Scalar Ω}

variable {Y : ℝ → H Ω} {V : H Ω} {Z W : ℝ → Scalar Ω} {σ : ι → ℝ → ℝ}
open SingleControl.Pulse.Cartesian.Flux


theorem finite_kinetic (dom : Domain Ω Γ) (a : JumpLaw T u D U (ends p) d) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, ‖U t‖ ≤ B := by
  let e := fun r => 2*‖D r (u r)‖ + ‖curl Ω (u r)‖^2
  have hi : Integrable e (time T) :=
    ((power_integrable a.load a.graph).norm.const_mul 2).add
      (((curl Ω).comp_memLp' a.graph).integrable_norm_pow (by norm_num))
  have he (r : ℝ) : 0 ≤ e r := add_nonneg (by positivity) (sq_nonneg _)
  have h (r : ℝ) : 2*D r (u r) + ‖curl Ω (u r)‖^2 ≤ e r :=
    add_le_add_left (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) _
  refine ⟨√(majorant U (ends p) d e T),fun t ht => Real.le_sqrt_of_sq_le ?_⟩
  exact (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))).trans
    ((a.majorize dom hi (Eventually.of_forall h) t ht).trans
      (majorant_mono U (ends p) d hi he ht ⟨ht.1.trans ht.2,le_rfl⟩ ht.2))

theorem graph_exists (dom : Domain Ω Γ) (a : JumpLaw T u D U (ends p) d)
    (hw : ∀ᵐ t ∂time T, curl Ω (u t) = W t)
    (hq : ∀ i, ContinuousOn (Q i) (Flux.times (p i).stop (p i).r)) :
    ∃ v : Cone.Rough.V Ω T,
      (∀ᵐ t ∂time T, curl Ω (v t) = remainder p Q W t) ∧
      (∀ᵐ t ∂time T, val Ω (v t) = without dom p Q U t) ∧
      ∃ B : ℝ, ∀ᵐ t ∂time T, ‖recover dom (remainder p Q W t)‖ ≤ B := by
  have hs (i : ι) : MemLp ((p i).window.indicator (Q i)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo).mpr
      ((hq i).memLp_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)
  have hm : MemLp (active p Q) 2 (time T) :=
    (memLp_finsetSum Finset.univ (f := fun i => (p i).window.indicator (Q i))
      (fun i _ => hs i)).mono_measure Measure.restrict_le_self
  have hz : MemLp (remainder p Q W) 2 (time T) :=
    (((curl Ω).comp_memLp' a.graph).ae_eq hw).sub hm
  let R := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have hr := R.comp_memLp' hz
  refine ⟨hr.toLp _,?_,?_,?_⟩
  · filter_upwards [hr.coeFn_toLp] with t ht
    rw [ht]
    exact curl_reconstruction dom.curl_bijective _
  · filter_upwards [hr.coeFn_toLp,a.agrees,hw] with t ht hU hW
    rw [ht]
    change recover dom (remainder p Q W t) = _
    rw [without,hU,remainder,← hW,map_sub]
    change val Ω (reconstruction dom.curl_bijective (curl Ω (u t))) - _ = _
    rw [reconstruction_curl]
  obtain ⟨B,hB⟩ := finite_kinetic dom a
  choose A hA using (fun i => isCompact_Icc.exists_bound_of_continuousOn (hq i))
  refine ⟨B + ‖recover dom‖ * ∑ i, |A i|,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,a.agrees,hw] with t ht hU hW
  have he : recover dom (W t) = U t := by
    rw [hU,← hW]
    change val Ω (reconstruction dom.curl_bijective (curl Ω (u t))) = _
    rw [reconstruction_curl]
  rw [remainder,map_sub,he]
  refine (norm_sub_le _ _).trans (add_le_add (hB t ht) (((recover dom).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => by
    by_cases h : t ∈ (p i).window
    · rw [indicator_of_mem h]
      exact (hA i t (Ioo_subset_Icc_self h)).trans (le_abs_self _)
    · rw [indicator_of_notMem h,norm_zero]
      exact abs_nonneg _))


end SingleControl.Calibration
