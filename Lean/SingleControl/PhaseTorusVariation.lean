module
public import SingleControl.PhaseTorusCarried
import Mathlib.Tactic.Abel

/-! # Differentiable representatives for Y′ and Y + (t-s)Y′ -/

@[expose] public noncomputable section
namespace SingleControl.Phases.Periodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic realize_injective)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.RotationEquations (mixed mixed_add mixed_sub)
open ControlFoundations.ScalarForcing (mixed_scale)
open ControlFoundations.AdjointMean (average)
open Planar.TorusCriterion (subinterval backward_linear slope_zero B_deriv tangent)
open SingleControl.Energy.Torus
open CanonicalLinearizedProjection (Family)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {F : Family}
  {Y Z W U D : ℝ → SmoothField} {v : SmoothField} {s S t a b : ℝ}
  {k : Energy.Forcing}

def speed (D Y : ℝ → SmoothField) (t : ℝ) := D t - B (Y t)
def variation (D Y : ℝ → SmoothField) (s t : ℝ) := Y t + (t-s) • speed D Y t
def frozen (D Y : ℝ → SmoothField) (t x : ℝ) := D t - B (Y x)

theorem speed_sol (hy : Path k S Y D) (ht : t ∈ Icc (0:ℝ) S) :
    speed D Y t ∈ solenoidalFields := solenoidalFields.sub_mem (hy.force _ ht).1 (B_sol _)

theorem variation_sol (hy : Path k S Y D) (s : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
    variation D Y s t ∈ solenoidalFields :=
  solenoidalFields.add_mem (hy.motion.sol _ ht) (solenoidalFields.smul_mem _ (speed_sol hy ht))

theorem derivative (hy : Path k S Y D) (m : ℕ) (ht : t ∈ Icc (0:ℝ) S) :
    HasDerivAt (fun x => realize m (Y x)) (realize m (speed D Y t)) t := by
  rw [speed,map_sub,realize_B]
  exact (driven hy).deriv m _ ht

theorem frozen_deriv (hy : Path k S Y D) (m : ℕ) (ht : t ∈ Icc (0:ℝ) S) :
    HasDerivAt (fun x => realize m (frozen D Y t x)) (-mixed m (Y t) (speed D Y t)) t := by
  simp only [frozen,map_sub]
  exact (B_deriv m (derivative hy (m+2) ht)).const_sub (realize m (D t))

theorem speed_contact (hy : Path k S Y D)
    (hf : ∀ t ∈ Icc (0:ℝ) S, realize m (D t) ∈ A) : Contact Y (speed D Y) S A := by
  intro t ht
  refine ⟨frozen D Y t,rfl,frozen_deriv hy m ht,?_⟩
  intro x hx
  change speed D Y x - frozen D Y t x ∈ solenoidalFields ∧
    average (speed D Y x - frozen D Y t x) = 0 ∧ _
  rw [speed,frozen,sub_sub_sub_cancel_right]
  refine ⟨solenoidalFields.sub_mem (hy.force _ hx).1 (hy.force _ ht).1,?_,?_⟩
  · change average (D x - D t) = 0
    rw [map_sub,show average (D x) = 0 from (hy.force _ hx).2,
      show average (D t) = 0 from (hy.force _ ht).2,sub_zero]
  · rw [map_sub]
    exact A.sub_mem (hf _ hx) (hf _ ht)

def representative (D Y : ℝ → SmoothField) (s t x : ℝ) :=
  Y x + (x-s) • frozen D Y t x - (x-t) • ((2:ℝ) • D t)

theorem rep_deriv (hy : Path k S Y D) (m : ℕ) (s : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
    HasDerivAt (fun x => realize m (representative D Y s t x))
      (-mixed m (Y t) (variation D Y s t)) t := by
  have h := ((derivative hy m ht).fun_add (((hasDerivAt_id' t).sub_const s).fun_smul
    (frozen_deriv hy m ht))).fun_sub
      (((hasDerivAt_id' t).sub_const t).smul_const ((2:ℝ) • realize m (D t)))
  simp only [one_smul,smul_neg,map_sub,frozen,speed,two_smul] at h
  simp only [representative,map_sub,map_add,map_smul,variation,mixed_add,mixed_scale,
    Planar.TorusCriterion.diagonal,two_smul,speed,frozen]
  convert h using 1
  abel

theorem variation_contact (hy : Path k S Y D) (s : ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) S, realize m (D t) ∈ A) : Contact Y (variation D Y s) S A := by
  intro t ht
  refine ⟨representative D Y s t,?_,rep_deriv hy m s ht,?_⟩
  · rw [representative,sub_self,zero_smul,sub_zero]
    rfl
  intro x hx
  change variation D Y s x - representative D Y s t x ∈ solenoidalFields ∧
    average (variation D Y s x - representative D Y s t x) = 0 ∧ _
  have he : variation D Y s x - representative D Y s t x =
      (x-s) • (D x - D t) + (x-t) • ((2:ℝ) • D t) := by
    simp only [variation,representative,speed,frozen,smul_sub]
    abel
  rw [he]
  refine ⟨solenoidalFields.add_mem (solenoidalFields.smul_mem _
    (solenoidalFields.sub_mem (hy.force _ hx).1 (hy.force _ ht).1))
    (solenoidalFields.smul_mem _ (solenoidalFields.smul_mem _ (hy.force _ ht).1)),?_,?_⟩
  · simp only [map_add,map_smul,map_sub,show average (D x) = 0 from (hy.force _ hx).2,
      show average (D t) = 0 from (hy.force _ ht).2,sub_zero,smul_zero,add_zero]
  · simp only [map_add,map_smul,map_sub]
    exact A.add_mem (A.smul_mem _ (A.sub_mem (hf _ hx) (hf _ ht)))
      (A.smul_mem _ (A.smul_mem _ (hf _ ht)))

end SingleControl.Phases.Periodic
