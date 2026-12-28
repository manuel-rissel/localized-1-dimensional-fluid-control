module

public import SingleControl.PulseKineticBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A monotone kinetic energy majorant for the train

Only the positive part of the work at a jump is charged. Keeping the
full time integral supplies a monotone majorant through unfinished slots.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 750000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {τ : ι → ℝ} {d : ι → H Ω}
  {U : ℝ → H Ω} {u : ℝ → X Ω} {D : ℝ → X Ω →L[ℝ] ℝ} {T : ℝ} {e : ℝ → ℝ}

def majorant (U : ℝ → H Ω) (τ : ι → ℝ) (d : ι → H Ω) (e : ℝ → ℝ) (t : ℝ) :=
  ‖U 0‖^2 + (∫ r in Ioc 0 t, e r) + ∑ i ∈ arrived τ t, max (jumpWork τ d U i) 0

theorem majorant_nonneg (U : ℝ → H Ω) (τ : ι → ℝ) (d : ι → H Ω)
    (he : ∀ r, 0 ≤ e r) (t : ℝ) : 0 ≤ majorant U τ d e t :=
  add_nonneg (add_nonneg (sq_nonneg _) (integral_nonneg he))
    (Finset.sum_nonneg (fun _ _ => le_max_right _ _))

theorem majorant_mono (U : ℝ → H Ω) (τ : ι → ℝ) (d : ι → H Ω)
    (hi : Integrable e (time T)) (he : ∀ r, 0 ≤ e r) :
    MonotoneOn (majorant U τ d e) (Icc 0 T) := by
  intro s _ t ht hst
  have hi' : IntegrableOn e (Ioc 0 t) := IntegrableOn.mono_set hi
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hh : arrived τ s ⊆ arrived τ t := fun _ h => mem_arrived.mpr ((mem_arrived.mp h).trans hst)
  exact add_le_add (add_le_add le_rfl (setIntegral_mono_set hi' (Eventually.of_forall he)
    (Eventually.of_forall fun _ => (fun mem : _ ∈ Ioc 0 s => Ioc_subset_Ioc_right hst mem))))
    (Finset.sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => le_max_right _ _))

theorem JumpLaw.majorize (a : JumpLaw T u D U τ d) (dom : Domain Ω Γ)
    (hi : Integrable e (time T))
    (he : ∀ᵐ r ∂time T, 2*D r (u r) + ‖curl Ω (u r)‖^2 ≤ e r)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖U t‖^2 + (∫ r in Ioc 0 t, ‖curl Ω (u r)‖^2) ≤ majorant U τ d e t := by
  have hs : volume.restrict (Ioc (0:ℝ) t) ≤ time T :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hp := (power_integrable a.load a.graph).mono_measure hs
  have hc : IntegrableOn (fun r => ‖curl Ω (u r)‖^2) (Ioc 0 t) :=
    (((curl Ω).comp_memLp' a.graph).mono_measure hs).integrable_norm_pow (by norm_num)
  have hv := integral_mono_ae ((hp.const_mul 2).add hc) (hi.mono_measure hs)
    (ae_mono hs he)
  simp only [Pi.add_apply] at hv
  rw [integral_add (hp.const_mul 2) hc,integral_const_mul] at hv
  have hj : ∑ i ∈ arrived τ t, jumpWork τ d U i ≤
      ∑ i ∈ arrived τ t, max (jumpWork τ d U i) 0 :=
    Finset.sum_le_sum (fun _ _ => le_max_left _ _)
  rw [a.power dom t ht,intervalIntegral.integral_of_le ht.1,majorant]
  linarith only [hj,hv]

end SingleControl.Pulse.Cartesian
