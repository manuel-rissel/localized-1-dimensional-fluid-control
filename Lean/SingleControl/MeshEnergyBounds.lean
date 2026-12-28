module
public import SingleControl.MeshEnergyData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Control of the nonlinear remainder and packet velocity -/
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

theorem Data.products :
    MemLp (inserted dom s.stop s.r Q Z (fun t => a t • V)) 2 (time s.stop) ∧
    ∀ᵐ t ∂volume, t ∈ Flux.times s.stop s.r → Flux.Valid dom (Q t) (Z t) (a t • V) := by
  exact window_products d.localMotion.cont d.packet d.radius d.width d.smooth.continuous d.gap
    d.agrees (ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc (d.start.trans (sub_le_self _ d.gap)) d.finish) d.background.bound)

theorem Data.kinetic (t : ℝ) :
    ‖recover dom (W t-pre s Q W t)‖^2 ≤ C := by
  rw [pre,Pi.sub_apply,sub_sub_cancel,SlotEnergy.extend]
  by_cases hi : t ∈ Flux.times s.stop s.r
  · rw [indicator_of_mem hi]
    exact (d.packet.physical t hi).kinetic.trans (mul_le_of_le_one_right d.width d.radius)
  rw [indicator_of_notMem hi,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact d.width

end SingleControl.Mesh.Energy
