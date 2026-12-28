module
public import SingleControl.ConeCost
public import SingleControl.ConeIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # From the weak equation to a scalar recursive estimate -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

def growth (d E M : ℝ) := E * (1/(d/(8*E)) * M^2)

theorem Path.recurrence {u z : V Ω T} {E : ℝ}
    (a : Path l ν x w (F+B u) U) (b : Path l ν y v (G+B z) W)
    (h : Domain Ω Γ) (hν : 0 < ν) (hB : Bounded B M)
    (hE : Real.exp (4*K^2/ν * ‖v‖^2) ≤ E) (Y Z : ℝ → H Ω)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    cost (δ h ν) w v U W t ≤ E * (‖x-y‖^2 + 1/δ h ν * ‖F-G‖^2) +
      cost (δ h ν) u z Y Z t / 8 +
      growth (δ h ν) E M * ∫ r in (0:ℝ)..t, cost (δ h ν) w v U W r := by
  let d := δ h ν
  have hd : 0 < d := δ_pos h hν
  have hp := (Real.exp_pos _).trans_le hE
  let η := d/(8*E)
  have hη : 0 < η := by unfold η; positivity
  let I := ∫ r in (0:ℝ)..t, cost d w v U W r
  have hi : 0 ≤ I := intervalIntegral.integral_nonneg ht.1
    (fun _ hr => (sq_nonneg _).trans (cost_floor hd w v U W hr.1))
  have hh : 0 ≤ ‖x-y‖^2 + (1/d * ‖F-G‖^2 + η*diff u z t + 1/η*M^2 * I) := by
    have := diff_nonneg u z ht.1
    positivity
  refine ((a.step b h hν hB hη t ht).trans (mul_le_mul_of_nonneg_right hE hh)).trans ?_
  have he : E * η = d/8 := by unfold η; field_simp
  have hb : d * diff u z t ≤ cost d u z Y Z t := le_add_of_nonneg_left (sq_nonneg _)
  change E * (‖x-y‖^2 + (1/d * ‖F-G‖^2 + η*diff u z t + 1/η*M^2 * I)) ≤
    E * (‖x-y‖^2 + 1/d * ‖F-G‖^2) + cost d u z Y Z t / 8 + E * (1/η*M^2) * I
  linear_combination 1/8*hb + diff u z t * he

end SingleControl.Cone.Rough
