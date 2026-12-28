module
public import SingleControl.CalibrationTerminal
public import SingleControl.ConeVelocityEstimate
import Mathlib.Tactic.Positivity

/-! # Terminal stability in the second limit -/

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


private theorem strong_from_bound {X : Type} [NormedAddCommGroup X] {u : ℕ → X} {w : X}
    {c : ℝ} {m : ℕ → ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, c * ‖u n - w‖^2 ≤ m n) (hm : Tendsto m atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 w) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hv : Tendsto (fun n => √(m n / c)) atTop (𝓝 0) := by
    simpa using (hm.div_const c).sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [h] with n hn
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).mpr hn)

theorem path_convergence (dom : Domain Ω Γ) (hT : 0 ≤ T)
    (hx : Tendsto x' atTop (𝓝 x)) (hF : Tendsto F' atTop (𝓝 F))
    (hd : ∀ n, DriftDistance (D n) B (e n)) (he : Tendsto e atTop (𝓝 0))
    {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 M)) (hb : ∀ n, Bounded (D n) (m n))
    (hu : ∀ n, Path l 1 (x' n) (u n) (F' n + D n (u n)) (U n))
    {W : ℝ → H Ω} (hw : Path l 1 x w (F+B w) W) :
    Tendsto u atTop (𝓝 w) := by
  let a := 2 / δ dom 1
  let b := (4*K^2/1+1)*‖w‖^2
  have h₁ : Tendsto (fun n => 2 * Real.exp (a * m n^2*T + b)) atTop
      (𝓝 (2 * Real.exp (a * M^2*T + b))) :=
    ((((hm.pow 2).const_mul a).mul_const T).add_const b).rexp.const_mul 2
  have h₂ := (tendsto_iff_norm_sub_tendsto_zero.mp hx).pow 2
  have h₃ := ((tendsto_iff_norm_sub_tendsto_zero.mp hF).pow 2).const_mul a
  have h₄ := (he.norm.pow 2).const_mul (‖curl Ω‖^2)
  have h₅ := h₁.mul (h₂.add (h₃.add h₄))
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,add_zero] at h₅
  refine strong_from_bound (δ_pos dom zero_lt_one) ?_ h₅
  exact Eventually.of_forall fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans
    ((hu n).driftCompare hw dom zero_lt_one (hb n) (hd n) T ⟨hT,le_rfl⟩)

theorem stable_terminal (dom : Domain Ω Γ) {s : ℝ} (hs : 0 < s) (hT : s < T)
    (hx : Tendsto x' atTop (𝓝 x)) (hF : Tendsto F' atTop (𝓝 F))
    (hd : ∀ n, DriftDistance (D n) B (e n)) (he : Tendsto e atTop (𝓝 0))
    {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 M)) (hb : ∀ n, Bounded (D n) (m n))
    (hu : ∀ n, Path l 1 (x' n) (u n) (F' n + D n (u n)) (U n))
    {W : ℝ → H Ω} (hw : Path l 1 x w (F+B w) W)
    {f : Lp (H Ω) 2 (time T)} {f' : ℕ → Lp (H Ω) 2 (time T)}
    (hf : Tendsto f' atTop (𝓝 f))
    (a : ∀ n, FinalBalance l s (f' n) (u n) (U n))
    (z : FinalBalance l s f w W) :
    Tendsto (fun n => curl Ω (strongValue Ω (U n T))) atTop
      (𝓝 (curl Ω (strongValue Ω (W T)))) := by
  have hv := path_convergence dom (hs.trans hT).le hx hF hd he hm hb hu hw
  have h₁ := (((val Ω).compLpL 2 (time T)).continuous.tendsto w).comp hv
  have hg := (variable_terminal_convergence dom hs hT hf a z h₁).2.2
  exact ((curl Ω).continuous.tendsto _).comp hg

end SingleControl.Calibration
