module
public import SingleControl.FrontSpeed
public import SingleControl.InjectDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Depth measured in regularized inlet travel time -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ A U : Set Plane} {ρ a b u F : Plane → ℝ} {η : ℝ}

def delay (ρ b : Plane → ℝ) (x : Plane) := -ρ x * (b x)⁻¹

theorem Regularizes.smooth (hb : Regularizes Ω F u b η) (h : Injection.Depth Ω ρ) :
    ContDiff ℝ ∞ (delay ρ b) :=
  h.smooth.neg.mul (hb.1.inv (fun x => (hb.2.1 x).1.ne'))

theorem Regularizes.positive (hb : Regularizes Ω F u b η) (h : Injection.Depth Ω ρ) :
    ∀ x ∈ Ω, 0 < delay ρ b x :=
  fun x hx => mul_pos (neg_pos.mpr (h.interior x hx)) (inv_pos.mpr (hb.2.1 x).1)

theorem delay_zero (h : Injection.Depth Ω ρ) (b : Plane → ℝ) :
    ∀ x ∈ frontier Ω, delay ρ b x = 0 := by
  intro x hx
  simp [delay,h.zero x hx]

theorem Regularizes.derivative (hb : Regularizes Ω F u b η) (h : Injection.Depth Ω ρ)
    {x : Plane} (hx : x ∈ frontier Ω) :
    fderiv ℝ (delay ρ b) x = (b x)⁻¹ • -fderiv ℝ ρ x := by
  have hd := (hb.1.inv (fun z => (hb.2.1 z).1.ne')).differentiable (by simp) x
  have hf := ((h.smooth.differentiable (by simp) x).hasFDerivAt.neg.mul hd.hasFDerivAt).fderiv
  simpa only [Pi.neg_apply,h.zero x hx,neg_zero,zero_smul,zero_add] using! hf

theorem Regularizes.norm (hb : Regularizes Ω F u b η) (h : Injection.Depth Ω ρ)
    {x : Plane} (hx : x ∈ frontier Ω) :
    ‖gradient (delay ρ b) x‖ = (b x)⁻¹ := by
  have he : gradient (delay ρ b) x = (b x)⁻¹ • -gradient ρ x := by
    ext i
    fin_cases i <;> simp [hb.derivative h hx]
  rw [he,norm_smul,norm_neg,h.normal _ hx,mul_one,Real.norm_of_nonneg
    (inv_nonneg.mpr (hb.2.1 x).1.le)]

def factor (a d : Plane → ℝ) (x : Plane) := a x * ‖gradient d x‖^2
def speed (ρ : Plane → ℝ) (Y : Plane → Plane) (x : Plane) := -fderiv ℝ ρ x (Y x)
def weight (u F : Plane → ℝ) (x : Plane) := F x * (u x)^2

theorem Regularizes.trace {Y : Plane → Plane}
    (hb : Regularizes Ω F (speed ρ Y) b η) (h : Injection.Depth Ω ρ) (hη : 0 < η)
    (hon : ∀ x ∈ frontier Ω, F x ≠ 0 → 0 < speed ρ Y x)
    {x : Plane} (hx : x ∈ frontier Ω) :
    let A := factor (weight (speed ρ Y) F) (delay ρ b) x
    |A - F x| ≤ η ∧ |A * (1 - fderiv ℝ (delay ρ b) x (Y x))| ≤ η := by
  have ha : factor (weight (speed ρ Y) F) (delay ρ b) x =
      F x * (speed ρ Y x / b x)^2 := by
    rw [factor,weight,hb.norm h hx,div_eq_mul_inv,mul_pow,mul_assoc]
  have he : fderiv ℝ (delay ρ b) x (Y x) = speed ρ Y x / b x := by
    rw [hb.derivative h hx,smul_apply,smul_eq_mul,neg_apply,speed,div_eq_mul_inv,mul_comm]
  dsimp only
  rw [ha,he]
  exact hb.error hη hon hx

end SingleControl.Reversal
