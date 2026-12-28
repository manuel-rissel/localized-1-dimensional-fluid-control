module

public import SingleControl.PulseIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Variation of the tested velocity equation with pulses and jumps

A pulse rate contributes its L¹ norm times the norm of the fixed test.
All jump terms enter through their scalar absolute values.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T B C D : ℝ} {u b : ℝ → ℝ}

theorem Variation.integrated {s : Set ℝ} (hs : MeasurableSet s) (ht : s ⊆ Icc 0 T)
    {F : ℝ → E} (hi : IntegrableOn F s) (G : E) :
    Variation T ((∫ t in s, ‖F t‖)*‖G‖)
      (fun t => -(∫ x in Ioc 0 t ∩ s, ⟪F x,G⟫_ℝ)) := by
  have hh : IntegrableOn (fun x => ⟪F x,G⟫_ℝ) s := Integrable.inner_const hi G
  have hv := (Variation.rate ((hh.integrable_indicator hs).integrableOn
    (s := Icc 0 T))).neg
  simp only [norm_indicator_eq_indicator_norm,setIntegral_indicator hs,
    inter_eq_right.mpr ht] at hv
  apply hv.enlarge
  rw [← integral_mul_const]
  exact integral_mono (Integrable.norm hh) ((Integrable.norm hi).mul_const _)
    (fun t => norm_inner_le_norm _ _)

variable [Fintype ι] {p : ι → Slot} {F : ι → ℝ → E} {G : E}
  {J : ι → ℝ} {Δ : ℝ}

def CoefficientLaw (T : ℝ) (u b : ℝ → ℝ) (p : ι → Slot) (F : ι → ℝ → E) (G : E)
    (J : ι → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, u t = (u 0 + ∫ x in Ioc 0 t, b x) + ∑ i,
    (-(∫ x in Ioc 0 t ∩ Flux.times (p i).stop (p i).r, ⟪F i x,G⟫_ℝ) +
       if (p i).stop ≤ t then J i else 0)

theorem CoefficientLaw.variation (law : CoefficientLaw T u b p F G J)
    (hp : Packed T Δ p) (hb : IntegrableOn b (Icc 0 T))
    (hB : (∫ x in Icc 0 T, ‖b x‖) ≤ B)
    (hi : ∀ i, IntegrableOn (F i) (Flux.times (p i).stop (p i).r))
    (hc : ∑ i, (∫ x in Flux.times (p i).stop (p i).r, ‖F i x‖) ≤ C)
    (hd : ∑ i, |J i| ≤ D) : Variation T (B + (C*‖G‖ + D)) u := by
  have hv := ((Variation.constant T (u 0)).add (Variation.rate hb)).add
    (Variation.sum (fun i => (Variation.integrated measurableSet_Icc
      (slot_in_time hp i) (hi i) G).add (Variation.jump T (p i).stop (J i))))
  refine (hv.congr (fun t ht => (law t ht).symm)).enlarge ?_
  rw [zero_add,Finset.sum_add_distrib,← Finset.sum_mul]
  exact add_le_add hB (add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) hd)

end SingleControl.Pulse.Cartesian
