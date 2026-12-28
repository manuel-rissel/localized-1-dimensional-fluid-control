module
public import SingleControl.JointWallLocal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Operator norm control of the variational drift -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


abbrev Op (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

abbrev Drift (Ω : Set Plane) (d : ℝ) := Op (V Ω d) (Load Ω d)

variable {B B' : Drift Ω d} {L L' : ℝ → Scalar Ω →L[ℝ] H Ω}

theorem transport_delta
    (hl : Multiplies d (fun t => α t • Y) L)
    (hl' : Multiplies d (fun t => β t • Y) L')
    (hb : Transported B L) (hb' : Transported B' L')
    (hC : 0 ≤ C) (hy : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ C) (hM : 0 ≤ M)
    (ha : ∀ t ∈ Icc 0 d, ‖α t-β t‖ ≤ M) :
    ‖B-B'‖ ≤ ‖curl Ω‖ * (M*C) * ‖val Ω‖ := by
  let D := (memLp_const (μ := time d) (p := 2) (M*C)).toLp _
  have he : ⇑D =ᵐ[time d] fun _ => M*C := (memLp_const _).coeFn_toLp
  have hd : VelocityDistance (fun t => α t • Y) (fun t => β t • Y) D := by
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t ht hi
    filter_upwards [hy,Lp.coeFn_smul (α t) Y,Lp.coeFn_smul (β t) Y] with x hx h₁ h₂
    rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,← sub_smul,norm_smul,ht]
    exact mul_le_mul (ha t hi) hx (norm_nonneg _) hM
  refine (B-B').opNorm_le_bound (by positivity) (fun w => ?_)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he,hb.distance hb' hl hl' hd w,Lp.coeFn_sub (B w) (B' w)] with t ht hh ht'
  rw [sub_apply,ht',Pi.sub_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
  rw [sub_apply,Real.norm_eq_abs]
  apply (hh z).trans
  rw [ht,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hM hC)]
  apply (mul_le_mul_of_nonneg_left ((val Ω).le_opNorm z) (by positivity)).trans_eq
  ring

end SingleControl.JointWall
