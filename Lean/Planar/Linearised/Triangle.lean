module

public import Planar.Linearised.Restart
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Changing the order of integration in the two oriented time triangles -/
@[expose] public noncomputable section
namespace Planar.Linearised
open Set MeasureTheory Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 1300000

private theorem triangle_le {s t : ℝ} (hst : s ≤ t) {f : ℝ → ℝ → E}
    (hf : Continuous (uncurry f)) :
    (∫ r in s..t, ∫ a in s..r, f r a) = ∫ a in s..t, ∫ r in a..t, f r a := by
  let A := Icc s t
  let B := {p : ℝ × ℝ | p.2 ≤ p.1}
  let g := B.indicator (uncurry f)
  have hB : MeasurableSet B := isClosed_le continuous_snd continuous_fst |>.measurableSet
  have hi : Integrable g ((volume.restrict A).prod (volume.restrict A)) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hB
  rw [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hst,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ ((integral_integral_swap (f := fun r a => g (r,a)) hi).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    have he : (fun a => g (r,a)) = (Iic r).indicator (f r) := by
      funext a
      by_cases h : a ≤ r <;> simp [g,B,h]
    dsimp only
    rw [intervalIntegral.integral_of_le hr.1,← integral_Icc_eq_integral_Ioc,he,
      integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      show Iic r ∩ A = Icc s r by ext; simp [A]; grind]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro a ha
    have he : (fun r => g (r,a)) = (Ici a).indicator (fun r => f r a) := by
      funext r
      by_cases h : a ≤ r <;> simp [g,B,h]
    dsimp only
    rw [intervalIntegral.integral_of_le ha.2,← integral_Icc_eq_integral_Ioc,he,
      integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      show Ici a ∩ A = Icc a t by ext; simp [A]; grind]

theorem triangle (s t : ℝ) {f : ℝ → ℝ → E} (hf : Continuous (uncurry f)) :
    (∫ r in s..t, ∫ a in s..r, f r a) = ∫ a in s..t, ∫ r in a..t, f r a := by
  rcases le_total s t with h | h
  · exact triangle_le h hf
  · have he := triangle_le h (f := fun a r => f r a) (hf.comp continuous_swap)
    rw [intervalIntegral.integral_symm t s,intervalIntegral.integral_symm (f :=
      fun a => ∫ r in a..t, f r a) t s]
    simp_rw [intervalIntegral.integral_symm _ s,intervalIntegral.integral_symm t _,
      intervalIntegral.integral_neg,neg_neg]
    exact he.symm

end Planar.Linearised
