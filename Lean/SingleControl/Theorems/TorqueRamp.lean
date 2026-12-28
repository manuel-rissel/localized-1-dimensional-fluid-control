module
public import SingleControl.Theorems.TorquePair
public import Planar.DiskControl.Ramp
public import SingleControl.EnergyBound
public import Planar.WallEvolution.Stationary

/-! # Viscous cancellation along the affine moment path -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample DiskControl
open SingleControl.Energy
open SingleControl.UniformReturn SingleControl.UniformReturn.Bounded
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {o : Plane} {R : ℝ}
variable {U V : Data Ω} {K l L T ν a b h m d M : ℝ}

theorem Circular.level (p : Circular dom o U V) (ν h d m : ℝ) :
    angular dom (view dom (ramp U V ν h d m)) = m := by
  rw [DiskControl.ramp,view_add,view_smul,view_smul,map_add,map_smul,map_smul,p.initial,p.unit]
  simp

theorem Circular.valid (p : Circular dom o U V) (ν h d m : ℝ) :
    ramp U V ν h d m ∈ Passage.valid dom :=
  (Passage.valid dom).add_mem ((Passage.valid dom).smul_mem _ p.first.1)
    ((Passage.valid dom).smul_mem _ p.second.1)

theorem Circular.cancel (p : Circular dom o U V) (ν h d m : ℝ) :
    drift ν (ramp U V ν h d m) - (ν * (d/(ν*h))) • V.1 =
      (ν*m) • V.2.2.2 :=
  (p.first.quiet p.first).drift (p.first.quiet p.second) (p.second.quiet p.first)
    (p.second.quiet p.second) p.next _ _ _

theorem Circular.quiet (p : Circular dom o U V) (a b : ℝ) :
    selfAdvection (a • U + b • V) = 0 := by
  have h := (p.first.quiet p.first).drift (p.first.quiet p.second) (p.second.quiet p.first)
    (p.second.quiet p.second) p.next a b 0
  simpa only [drift,selfAdvection,zero_smul,zero_mul,sub_zero,zero_sub,neg_eq_zero] using h

def line (U V : Data Ω) (ν h d m t : ℝ) : Data Ω :=
  ramp U V ν h d (m+t*(d/h))

theorem line_continuous (U V : Data Ω) (ν h d m : ℝ) :
    Continuous (line U V ν h d m) :=
  continuous_const.add
    ((continuous_const.add (continuous_id.mul continuous_const)).smul continuous_const)

theorem line_start (U V : Data Ω) (ν h d m : ℝ) :
    line U V ν h d m 0 = ramp U V ν h d m := by simp [line]

theorem line_end (hh : 0 < h) (U V : Data Ω) (ν d m : ℝ) :
    line U V ν h d m h = ramp U V ν h d (m+d) := by simp only [line,mul_div_cancel₀ _ hh.ne']

/-- Cancellation takes place before estimating the forcing. Only the
bounded affine coefficient multiplies the second Laplacian. -/
theorem Circular.residual (p : Circular dom o U V) (ν h d m t : ℝ) :
    required dom ν (line U V ν h d m) (fun _ => (ν * (d/(ν*h))) • V.1) t =
      -(ν * (m+t*(d/h))) • curlVelocity dom V.2.2.2 := by
  rw [required,line,← neg_sub,p.cancel,map_neg,map_smul,neg_smul]

theorem gradient_estimate (k : VelocityInterpolation Ω K) (hu : U ∈ valid dom) :
    ∃ A : ℝ, 0 ≤ A ∧ Dominated dom k A U := by
  obtain ⟨D,hd,he⟩ := valid_advection hu hu
  obtain ⟨A,hA,hf⟩ := (of_driven (stationary hu hd he 1)).gradient_bound
  exact ⟨A,hA,leading dom k hu (hf 0 (left_mem_Icc.mpr zero_le_one))⟩

end SingleControl.Theorems.Torque
