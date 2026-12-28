module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A summable majorant for the Volterra series -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

variable {M : ℝ}

def majorant (M C : ℝ) (n : ℕ) (u : ℝ) := M * ((C*u)^n / (n.factorial : ℝ))

theorem majorant_nonneg (hM : 0 ≤ M) (hC : 0 ≤ C) (n : ℕ) (ht : 0 ≤ t) :
    0 ≤ majorant M C n t := by unfold majorant; positivity

theorem majorant_le (hM : 0 ≤ M) (hC : 0 ≤ C) (n : ℕ) (ht : 0 ≤ t) (htu : t ≤ S) :
    majorant M C n t ≤ majorant M C n S := by
  unfold majorant
  gcongr

theorem majorant_summable (M C t : ℝ) : Summable (fun n => majorant M C n t) :=
  (Real.summable_pow_div_factorial (C*t)).mul_left M

theorem majorant_succ (M C s t : ℝ) (n : ℕ) :
    (∫ r in s..t, C * majorant M C n (r-s)) = majorant M C (n+1) (t-s) := by
  have h (r : ℝ) : C * majorant M C n (r-s) =
      (M*C^(n+1) / n.factorial) * (r-s)^n := by
    rw [majorant,mul_pow,pow_succ]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (f := fun u : ℝ => u^n),integral_pow,
    sub_self,zero_pow (Nat.succ_ne_zero _),sub_zero,majorant,mul_pow,Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Planar.Interior.SmoothReturn
