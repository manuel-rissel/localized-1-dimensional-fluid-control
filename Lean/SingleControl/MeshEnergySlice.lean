module
public import SingleControl.MeshEnergyLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Local sampling slices for signed pulses of bounded total variation -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time shift_ae)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {s : Pulse.Slot} {g v T A B C R X : ℝ}
  {dom : Domain (interior E) Γ} {z ψ z₁ : Scalar (interior E)} {V H₀ D₀ D₁ : H (interior E)}
  {a b c : ℝ → ℝ} {W Q Z : ℝ → Scalar (interior E)} {P G L F : ℝ → H (interior E)}
variable {u : Flow}

variable (d : Data dom s g T A B C X V a b c z z₁ D₀ D₁ W Q Z P G L F u)
include d

theorem Data.slice :
    Nonempty (Slice dom s g (Energy.budget dom z V D₀ A B C T X) Z Q (fun t => a t • V)) := by
  let R := Energy.budget dom z V D₀ A B C T X
  have hR : 0 ≤ R := le_max_left _ _
  have h₁ : SlotEnergy.factor dom A B ≤ R := le_max_of_le_right (le_max_left _ _)
  have h₂ : A*‖z‖ ≤ R := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₃ : forceBudget D₀ A T X ≤ R :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have h₄ : totalToll dom z V A B C T X ≤ R :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  obtain ⟨H₀,hw,_⟩ := potential_weak dom z
  have hf := d.continuous
  have hm := local_balance d.localMotion d.start d.gap d.passive hw d.smooth
  have hl := d.law hw h₁
  have hc := d.smooth.continuous
  have ha : Continuous (a ∘ shift s g) := hc.comp (continuous_const.add continuous_id)
  let r := shift s g
  refine ⟨⟨pre s Q W ∘ r,lifted s Q W a z ∘ r,homGrad s L G a D₀ ∘ r,
    net s Q V F G P L a b H₀ ∘ r,bodyLift F a D₀ ∘ r,
    fun t => toll dom z V A B C (b (r t)) (deriv a (r t)),?_,
    ⟨hR,?_,hf,?_,hm.1,d.gradient_square,hl.mono (fun _ h => h.1),hm.2,
      hl.mono (fun _ h => Or.inr h.2),shift_square d.start d.finish (body_square d.force hc D₀),
      (force_budget d.start d.finish d.gap d.force hc D₀ d.amplitude d.energy).trans h₃,
      shift_square d.start le_rfl d.products.1,d.toll_cont.integrableOn_Icc,?_,
      (toll_budget z V dom d.start d.finish d.gap d.base d.lift.nonneg C d.smooth d.pulse
        d.stream d.budget d.variation).trans h₄⟩⟩⟩
  · intro t ht
    exact d.agrees ⟨lt_add_of_pos_right _ ht.1,(add_lt_add_right ht.2 _).trans_eq Slice.stop_eq⟩
  · exact hf.sub (ha.smul continuous_const).continuousOn
  · intro t ht
    change ‖pre s Q W (r t) - (pre s Q W (r t) - a (r t) • z)‖ ≤ R
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (d.amplitude _ (Icc_subset_Icc d.start d.finish (shift_into s g ht))) (norm_nonneg _)).trans h₂
  intro t _
  exact add_nonneg (charge_nonneg _ _ _ d.base d.lift.nonneg _ _)
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))

end SingleControl.Mesh.Energy
