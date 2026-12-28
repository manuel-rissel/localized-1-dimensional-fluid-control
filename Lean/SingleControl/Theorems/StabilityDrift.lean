module

public import SingleControl.ConeDataStability
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The mixed drift norm for the rough wall equation

Taking the spatial essential supremum is Borel measurable on the
ambient spatial L² space. This follows by passing to an almost everywhere
convergent subsequence in each closed sublevel. Only the real supremum
function needs to be strongly measurable in time.
-/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set MeasureTheory Filter Topology LocalizedBoundary LocalizedBoundary.Spatial
open scoped ENNReal

variable {Ω : Set Plane} {T M N : ℝ} {Z Z' : ℝ → H Ω}

/-- Closedness in L² of every spatial essential-supremum sublevel. -/
theorem isClosed_spatial_bound (Ω : Set Plane) (a : ℝ≥0∞) :
    IsClosed {v : H Ω | eLpNormEssSup (⇑v) (volume.restrict Ω) ≤ a} := by
  apply IsSeqClosed.isClosed
  intro u v hu h
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hb (n : ℕ) : ∀ᵐ x ∂volume.restrict Ω, ‖u (φ n) x‖ₑ ≤ a :=
    (enorm_ae_le_eLpNormEssSup (⇑(u (φ n))) _).mono fun _ hx => hx.trans (hu (φ n))
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [ae_all_iff.mpr hb,hφ] with x hx he
  exact le_of_tendsto' he.enorm hx

/-- Spatial essential supremum of the difference at each time. -/
def driftGap (Z Z' : ℝ → H Ω) (t : ℝ) : ℝ≥0∞ :=
  eLpNormEssSup (⇑(Z t - Z' t)) (volume.restrict Ω)

namespace Velocity
variable (hz : Velocity T M Z) (hz' : Velocity T N Z')

include hz hz' in
theorem driftGap_bound :
    ∀ᵐ t ∂time T, driftGap Z Z' t ≤ ENNReal.ofReal (M+N) := by
  filter_upwards [hz.bound,hz'.bound] with t h₁ h₂
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [h₁,h₂,Lp.coeFn_sub (Z t) (Z' t)] with x hx hx' he
  rw [he,Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add hx hx')

include hz hz' in
theorem driftGap_memLp : MemLp (fun t => (driftGap Z Z' t).toReal) 2 (time T) := by
  let : MeasurableSpace (H Ω) := borel (H Ω)
  let : BorelSpace (H Ω) := ⟨rfl⟩
  have hm : Measurable (fun v : H Ω => eLpNormEssSup (⇑v) (volume.restrict Ω)) :=
    measurable_of_Iic fun a => (isClosed_spatial_bound Ω a).measurableSet
  have ht : AEStronglyMeasurable (fun t => (driftGap Z Z' t).toReal) (time T) :=
    aestronglyMeasurable_iff_aemeasurable.mpr
      (hm.ennreal_toReal.comp_aemeasurable (hz.measurable.sub hz'.measurable).aemeasurable)
  refine memLp_of_bounded (a := 0) (b := (ENNReal.ofReal (M+N)).toReal) ?_ ht 2
  filter_upwards [hz.driftGap_bound hz'] with t ht'
  exact ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.ofReal_ne_top ht'⟩

/-- The scalar L² representative of the exact spatial essential supremum. -/
def distanceProfile (hz : Velocity T M Z) (hz' : Velocity T N Z') : Lp ℝ 2 (time T) :=
  (hz.driftGap_memLp hz').toLp _

theorem distanceProfile_ae :
    ⇑(hz.distanceProfile hz') =ᵐ[time T] fun t => (driftGap Z Z' t).toReal :=
  (hz.driftGap_memLp hz').coeFn_toLp

theorem distanceProfile_sq :
    ‖hz.distanceProfile hz'‖ ^ 2 = ∫ t, (driftGap Z Z' t).toReal ^ 2 ∂time T := by
  rw [Lp.norm_sq_eq_integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [hz.distanceProfile_ae hz'] with t ht
  rw [ht,Real.norm_eq_abs,sq_abs]

theorem distanceProfile_majorizes :
    VelocityDistance Z Z' (hz.distanceProfile hz') := by
  filter_upwards [hz.distanceProfile_ae hz',hz.driftGap_bound hz'] with t he ht
  have hf : driftGap Z Z' t ≠ ⊤ := (ht.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [enorm_ae_le_eLpNormEssSup (⇑(Z t - Z' t)) (volume.restrict Ω),
    Lp.coeFn_sub (Z t) (Z' t)] with x hx he'
  rw [he',Pi.sub_apply,← ofReal_norm] at hx
  rw [he]
  have h := ENNReal.toReal_mono hf hx
  rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h

end Velocity
end SingleControl.Cone.Rough
