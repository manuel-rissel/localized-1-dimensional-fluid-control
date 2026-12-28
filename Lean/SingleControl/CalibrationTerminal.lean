module
public import SingleControl.CalibrationIdentify
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Free-interval smoothing of moving packet solutions -/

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

variable {x' : ℕ → H Ω} {F' : ℕ → Load Ω T} {D : ℕ → V Ω T →L[ℝ] Load Ω T}
  {e : ℕ → Lp ℝ 2 (time T)} {u : ℕ → V Ω T} {U : ℕ → ℝ → H Ω}
  {J : ℕ → ℝ → X Ω → ℝ}

variable {G : Load Ω T} {E : V Ω T →L[ℝ] Load Ω T} {w : V Ω T}

theorem terminal_convergence (dom : Domain Ω Γ) {s : ℝ} (hs : 0 < s) (hT : s < T) (hx : x ∈ Solenoidal Ω)
    (b : SequenceBounds u U C M)
    (ht : ∀ n, Tested l (x' n) (u n) (U n) (F' n + D n (u n)) (J n))
    (hx' : Tendsto x' atTop (𝓝 x)) (hf : Tendsto F' atTop (𝓝 F))
    (hd : ∀ n, DriftDistance (D n) B (e n)) (he : Tendsto e atTop (𝓝 0))
    (hj : PrefixLimit u J G E) {R : ℝ} (hb : Bounded (B+E) R)
    (hw : Solves l 1 x (B+E) (F+G) w)
    {W : ℝ → H Ω} {f : Lp (H Ω) 2 (time T)} {f' : ℕ → Lp (H Ω) 2 (time T)}
    (hF : Tendsto f' atTop (𝓝 f))
    (a : ∀ n, FinalBalance l s (f' n) (u n) (U n))
    (z : FinalBalance l s f w W) :
    Tendsto (fun n => curl Ω (strongValue Ω (U n T))) atTop
      (𝓝 (curl Ω (strongValue Ω (W T)))) := by
  have hv := velocity_convergence dom (hs.trans hT).le hx b ht hx' hf hd he hj hb hw
  have hg := (variable_terminal_convergence dom hs hT hF a z hv).2.2
  exact ((curl Ω).continuous.tendsto _).comp hg

end SingleControl.Calibration
