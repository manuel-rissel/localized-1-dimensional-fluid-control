module
public import SingleControl.MeshEnergyLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Lift and diffusion bounds on the translated slot -/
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

def budget (dom : Domain (interior E) Γ) (z : Scalar (interior E)) (V D₀ : H (interior E))
    (A B C T X : ℝ) :=
  max 0 (max (SlotEnergy.factor dom A B) (max (A*‖z‖)
    (max (forceBudget D₀ A T X) (totalToll dom z V A B C T X))))

variable (d : Data dom s g T A B C X V a b c z z₁ D₀ D₁ W Q Z P G L F u)
include d

theorem Data.continuous :
    ContinuousOn (pre s Q W ∘ shift s g) (Icc 0 (span s g)) :=
  (d.localMotion.cont.comp (continuous_const.add continuous_id).continuousOn
    (shift_into s g)).sub (shift_continuous d.start le_rfl
      (extend_continuous d.passive d.packet.cont (d.start.trans (sub_le_self _ d.gap))))

theorem Data.gradient_square :
    MemLp (homGrad s L G a D₀ ∘ shift s g) 2 (time (span s g)) := by
  have hd : MemLp (fun t => a t • D₀) 2 (time T) :=
    (d.smooth.continuous.smul (continuous_const (y := D₀))).continuousOn.memLp_of_subset_isCompact
      isCompact_Icc measurableSet_Icc (Subset.refl _)
  exact (d.localMotion.diff.sub (shift_square d.start d.finish (extend_square d.gradient T))).sub
    (shift_square d.start d.finish hd)

theorem Data.toll_cont :
    Continuous (fun t => toll dom z V A B C (b (shift s g t)) (deriv a (shift s g t))) := by
  have hi : Continuous (shift s g) := continuous_const.add continuous_id
  exact (continuous_const.add (continuous_const.mul (d.pulse.comp hi).norm)).add
    (((d.smooth.continuous_deriv (by simp)).comp hi).abs.mul continuous_const)

end SingleControl.Mesh.Energy
