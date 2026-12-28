module

public import SingleControl.Theorems.CellBounded
public import SingleControl.PulseMoment
import Mathlib.Tactic.Ring

/-!
# Absorbing a scalar amplitude into the wall shape

The rescaling preserves the drift coefficient and multiplies the solution
and its first moment by the same scalar. The identities hold even at zero.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Real

variable {b : ℝ → ℝ} {r t z : ℝ}

namespace Cell

/-- Rescale the solution, including the exponential bounds. -/
def scaled (A : ℝ) (c : Cell b (A*r)) : Cell (fun s => A * b s) r where
  H t z := A * c.H t z
  Hz t z := A * c.Hz t z
  Ht t z := A * c.Ht t z
  cont := continuous_const.mul c.cont
  contZ := continuous_const.mul c.contZ
  contT := continuous_const.mul c.contT
  init t ht := by rw [c.init t ht,mul_zero]
  wall t ht := by rw [c.wall t ht]
  space t ht z hz := (c.space t ht z hz).const_mul A
  pde t ht z hz := by
    convert (c.pde t ht z hz).const_mul A using 1
    ring
  time t ht z hz := (c.time t ht z hz).const_mul A
  C := |A| * c.C
  nonneg := mul_nonneg (abs_nonneg _) c.nonneg
  decay t ht z hz := by
    rw [abs_mul,abs_mul,mul_assoc]
    obtain ⟨hh,hd⟩ := c.decay t ht z hz
    exact ⟨mul_le_mul_of_nonneg_left hh (abs_nonneg _),mul_le_mul_of_nonneg_left hd (abs_nonneg _)⟩

theorem scaled_moment (A : ℝ) (c : Cell b (A*r)) : (scaled A c).moment = A * c.moment := by
  unfold moment
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun z _ => mul_left_comm z A (c.H 1 z)

/-- The scaled wall problem at parameter r is the original one at Ar. -/
theorem amplitude_value (hb : Continuous b) (A : ℝ) (c : Cell b (A*r))
    (d : Cell (fun s => A * b s) r) (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    d.H t z = A * c.H t z :=
  d.boundedCell.unique (scaled A c).boundedCell (continuous_const.mul hb) ht hz

theorem amplitude_moment (hb : Continuous b) (A : ℝ) (c : Cell b (A*r))
    (d : Cell (fun s => A * b s) r) : d.moment = A * c.moment := by
  rw [← scaled_moment A c]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  exact congrArg (z * ·) (amplitude_value hb A c d ⟨zero_le_one,le_rfl⟩ hz.out.le)

/-- With zero trace the bounded solution vanishes on the entire slab. -/
theorem zero_input (c : BoundedCell 0 r) (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    c.H t z = 0 := by
  let d : BoundedCell 0 r := {
    H := fun _ _ => 0
    Hz := fun _ _ => 0
    cont := continuousOn_const
    bound := ⟨0,fun _ _ _ _ => abs_zero.le⟩
    init := fun _ _ => rfl
    wall := fun _ _ => rfl
    space := fun _ _ z _ => hasDerivAt_const z 0
    pde := fun t _ z _ => ⟨0,hasDerivAt_const t 0,by
      rw [mul_zero,sub_zero]
      exact hasDerivAt_const z 0⟩ }
  exact c.unique d continuous_const ht hz

theorem zero_moment (c : Cell 0 r) : c.moment = 0 := by
  rw [moment]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  exact mul_eq_zero_of_right z (zero_input c.boundedCell ⟨zero_le_one,le_rfl⟩ hz.out.le)

end Cell

/-- Scaling a smooth zero-integral pulse preserves its admissibility. -/
theorem Shape.amplitude (hb : Shape b) (A : ℝ) : Shape (fun s => A * b s) := by
  refine ⟨contDiff_const.mul hb.smooth,tsupport_mul_subset_right.trans hb.support,?_⟩
  rw [primitive,intervalIntegral.integral_const_mul,show (∫ t in (0:ℝ)..1, b t) = 0 from hb.zero,
    mul_zero]

theorem Shape.amplitude_M (hb : Shape b) (A r : ℝ) :
    (hb.amplitude A).M r = A * hb.M (A*r) :=
  Cell.amplitude_moment hb.smooth.continuous A (hb.cells (A*r)) ((hb.amplitude A).cells r)

/-- The physical signal is unchanged by putting the amplitude into the shape. -/
def Slot.normalized (p : Slot) : Slot where
  shape s := p.A * p.shape s
  valid := p.valid.amplitude p.A
  A := 1
  r := p.r
  pos := p.pos
  stop := p.stop

theorem Slot.normalized_signal (p : Slot) : p.normalized.signal = p.signal := by
  funext s
  change 1 / p.r * (p.A * p.shape (p.phase s)) = p.A / p.r * p.shape (p.phase s)
  ring

end SingleControl.Pulse
