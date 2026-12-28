module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Profiles
public import ControlFoundations.ConnectedLocalForcing
public import ControlFoundations.LocalLift
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Rotated centers for the medium and small vortices -/

@[expose] public section
noncomputable section
namespace ControlFoundations.CircularReduction

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev
open LensRotation PhysicalTranslatedInteractions TranslatedInteractions
open CoreTransportSobolev PhysicalControlReachability PhysicalStress
open DistributionVortex DistributionAffine2D KillingRigidity
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

def center (a t : ℝ) : Plane := rotation (Circle.exp t) (Profiles.seedCenter a)
def anchor (a t : ℝ) : Plane := rotation (Circle.exp t) (Profiles.anchor a)

theorem center_continuous (a : ℝ) : Continuous (center a) := by
  have he : center a = fun t =>
      (((Circle.exp t : ℂ).re * (Profiles.seedCenter a).1 -
        (Circle.exp t : ℂ).im * (Profiles.seedCenter a).2),
       ((Circle.exp t : ℂ).im * (Profiles.seedCenter a).1 +
        (Circle.exp t : ℂ).re * (Profiles.seedCenter a).2)) := by
    funext t
    exact rotation_formula _ _
  rw [he]
  fun_prop

@[simp] theorem center_zero (a : ℝ) : center a 0 = Profiles.seedCenter a := by
  simp [center,rotation_formula]

@[simp] theorem anchor_zero (a : ℝ) : anchor a 0 = Profiles.anchor a := by
  simp [anchor,rotation_formula]

@[simp] theorem center_pi (a : ℝ) : center a Real.pi = -Profiles.seedCenter a := by
  apply Prod.ext <;> simp [center,rotation_formula,Circle.coe_exp,Complex.exp_pi_mul_I]

@[simp] theorem anchor_pi (a : ℝ) : anchor a Real.pi = -Profiles.anchor a := by
  apply Prod.ext <;> simp [anchor,rotation_formula,Circle.coe_exp,Complex.exp_pi_mul_I]

/-- Moving the small vortex while fixing the medium vortex. -/
def MovingCompositeAvailable (ν : ℝ) (hν : 0 < ν) (m : ℕ)
    {a : ℝ} (ha : 0 < a) : Prop :=
  ∀ t : ℝ, ∀ z ∈ Metric.ball (center a t) (a/100),
    (Profiles.system ν hν m ha).Available
      (realize m (Profiles.composite (show 0 < a/50 by positivity)
        (show 0 < a/1000 by positivity) (anchor a t) z))

def localRegion (a : ℝ) : Set Plane := Metric.ball (Profiles.seedCenter a) (a/200)

end ControlFoundations.CircularReduction
