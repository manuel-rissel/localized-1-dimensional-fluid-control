module
public import SingleControl.MeshEnergyFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Transport identity for a signed injection -/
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

theorem signed_transport {t : ℝ}
    (hV : Wind V) (hb : Function.support b ⊆ s.window)
    (ha : Flux.Advects dom (W t) (a t • V) V (b t) (P t))
    (hv : t ∈ Flux.times s.stop s.r → Flux.Valid dom (Q t) (Z t) (a t • V))
    (hZ : pre s Q W t = Z t) :
    Transports (pre s Q W t) (air dom (W t) V (a t+b t))
      (signedAdvection s Q V P b t - inserted dom s.stop s.r Q Z (fun r => a r • V) t) := by
  rw [signedAdvection,Pi.sub_apply,inserted,SlotEnergy.extend]
  by_cases hh : t ∈ Flux.times s.stop s.r
  · have hw : W t = pre s Q W t + Q t := by
      rw [pre,Pi.sub_apply,SlotEnergy.extend,indicator_of_mem hh,sub_add_cancel]
    rw [indicator_of_mem hh,indicator_of_mem hh,signedDrift,hZ]
    rw [hZ] at hw
    exact during hV hw ha (hv hh)
  have h₀ : b t = 0 := Function.notMem_support.mp
    (fun h => hh (Ioo_subset_Icc_self (hb h)))
  rw [h₀] at ha
  rw [indicator_of_notMem hh,indicator_of_notMem hh,pre,Pi.sub_apply,SlotEnergy.extend,
    indicator_of_notMem hh,sub_zero,h₀,sub_zero]
  exact SlotEnergy.outside ha

end SingleControl.Mesh.Energy
