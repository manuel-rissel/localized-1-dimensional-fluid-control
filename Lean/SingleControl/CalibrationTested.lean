module
public import SingleControl.CalibrationMask
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # The weak equation with moving masks and signed jumps -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1400000

variable {Ω Γ : Set Plane} {T t K C M : ℝ} {l : VelocityInterpolation Ω K}
  {B B' : V Ω T →L[ℝ] Load Ω T} {d : Lp ℝ 2 (time T)}

variable {x y : H Ω} {u : V Ω T} {U : ℝ → H Ω} {F : Load Ω T}
  {J : ℝ → X Ω → ℝ}

/-- Signed impulses include displacement, incoming preparation, signed
transport during the slot and the residual nonlinear flux. -/
def Tested (l : VelocityInterpolation Ω K) (x : H Ω) (u : V Ω T) (U : ℝ → H Ω)
    (F : Load Ω T) (J : ℝ → X Ω → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z : X Ω, ⟪val Ω z,U t⟫_ℝ =
    ⟪val Ω z,x⟫_ℝ + (∫ r in (0:ℝ)..t, rhs l 1 u F r z) + J t z

def excess (x y : H Ω) (R : Load Ω T)
    (J : ℝ → X Ω → ℝ) (t : ℝ) (z : X Ω) :=
  ⟪val Ω z,y-x⟫_ℝ + ((∫ r in (0:ℝ)..t, R r z) + J t z)

theorem extra_sum {W : Type} [AddCommGroup W] (f b b' : W) :
    f+b' = f+b+(b'-b) := by abel

theorem Tested.modes (dom : Domain Ω Γ) (m : DirichletModes Ω)
    {F₀ F₁ : Load Ω T} (ht : Tested l y u U F J)
    (hb : F = F₀ + F₁)
    (hu : ∀ᵐ r ∂time T, val Ω (u r) = U r)
    (he : ∀ᵐ r ∂time T, ‖val Ω (u r)‖ ≤ C)
    (i : m.ι) :
    ∀ᵐ t ∂time T, ⟪(m.velocity i).val,val Ω (u t)⟫_ℝ =
      dom.coeff m x (rhs l 1 u F₀) i t +
        excess x y F₁ J t (dom.modeJet m i) := by
  filter_upwards [hu,ae_restrict_mem measurableSet_Icc] with t ha h
  have hj := ht t h (dom.modeJet m i)
  rw [hb,integrated_add dom m l 1 u F₀ F₁ he i h,dom.modeJet_val] at hj
  rw [ha,hj,Domain.coeff,excess,dom.modeJet_val,inner_sub_right]
  abel

theorem excess_limit (dom : Domain Ω Γ)
    {u : ℕ → V Ω T} {x' : ℕ → H Ω} {D : ℕ → V Ω T →L[ℝ] Load Ω T}
    {e : ℕ → Lp ℝ 2 (time T)} {J : ℕ → ℝ → X Ω → ℝ} {Z : Load Ω T}
    (hx : Tendsto x' atTop (𝓝 x))
    (hd : ∀ n, DriftDistance (D n) B (e n)) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n, ‖(curl Ω).compLpL 2 (time T) (u n)‖ ≤ M)
    (hj : ∀ t ∈ Icc 0 T, ∀ z, Tendsto (fun n => J n t z) atTop
      (𝓝 (∫ r in (0:ℝ)..t, Z r z)))
    (ht : t ∈ Icc 0 T) (z : X Ω) :
    Tendsto (fun n => excess x (x' n) (D n (u n) - B (u n)) (J n) t z) atTop
      (𝓝 (∫ r in (0:ℝ)..t, Z r z)) := by
  have hy := (tendsto_const_nhds (x := val Ω z)).inner (𝕜 := ℝ) (hx.sub_const x)
  simpa only [sub_self,inner_zero_right,zero_add,excess] using!
    hy.add ((drift_vanishes dom hd he hb ht z).add (hj t ht z))

end SingleControl.Calibration
