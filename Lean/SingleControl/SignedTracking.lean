module
public import SingleControl.SignedPerturb
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform comparison along a signed characteristic -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {M : ℝ} {g : Extension.Flow K ψ}
    {B : Extension.Flow (closure Ω) χ}


variable {L : ℝ} {x y : Plane}

theorem common_lip (dom : Domain Ω Γ) (g : Extension.Flow K ψ) (t : ℝ) :
    ∃ L : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖t • g.Z x - t • g.Z y‖ ≤ L * ‖x-y‖ := by
  obtain ⟨R,hR⟩ := dom.bounded.closure.subset_closedBall (0:Plane)
  obtain ⟨L,hL⟩ := (g.smooth.const_smul t).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0:Plane) R) (isCompact_closedBall _ _)
  refine ⟨L,?_⟩
  intro x hx y hy
  simpa only [dist_eq_norm] using hL.dist_le_mul x (hR hx) y (hR hy)

theorem speed_error (h : ‖(-r) • B.Z x - t • g.Z x‖ ≤ r*M)
    (hl : ‖t • g.Z x - t • g.Z y‖ ≤ L * ‖x-y‖) (ha : |a| ≤ 1) :
    ‖(a*(-r)) • B.Z x - (a*t) • g.Z y‖ ≤ L * ‖x-y‖ + r*M := by
  rw [← smul_smul,← smul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,add_comm]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h hl))

theorem clock_curve (g : Extension.Flow K ψ) (a : ℝ) (x : Plane) (s : ℝ) :
    HasDerivAt (fun b => g.Φ (a*b) x) (a • g.Z (g.Φ (a*s) x)) s := by
  simpa only [Function.comp_def,mul_one] using
    (g.curve x (a*s)).scomp s ((hasDerivAt_id' s).const_mul a)

/-- Only times strictly before the endpoint require the perturbed
path to stay in the closed fluid. This allows use at a first contact. -/
theorem tracking (hl : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖t • g.Z x - t • g.Z y‖ ≤ L * ‖x-y‖)
    (hb : ∀ x ∈ closure Ω, ‖(-r) • B.Z x - t • g.Z x‖ ≤ r*M)
    (ha : |a| ≤ 1)
    (hx : ∀ s ∈ Ico (0:ℝ) 1, B.Φ (a*(-r)*s) x ∈ closure Ω)
    (hy : ∀ s ∈ Ico (0:ℝ) 1, g.Φ (a*t*s) x ∈ closure Ω) :
    dist (B.Φ (a*(-r)) x) (g.Φ (a*t) x) ≤ gronwallBound 0 L (r*M) 1 := by
  let d := fun s : ℝ => B.Φ (a*(-r)*s) x - g.Φ (a*t*s) x
  let v := fun s : ℝ => (a*(-r)) • B.Z (B.Φ (a*(-r)*s) x) -
    (a*t) • g.Z (g.Φ (a*t*s) x)
  have hd (s : ℝ) : HasDerivAt d (v s) s :=
    (clock_curve B _ x _).sub (clock_curve g _ x _)
  have hc : Continuous d := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have h₀ : ‖d 0‖ ≤ 0 := by simp [d,B.identity,g.identity]
  have hp (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖v s‖ ≤ L * ‖d s‖ + r*M :=
    speed_error (hb _ (hx _ hs)) (hl _ (hx _ hs) _ (hy _ hs)) ha
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc.continuousOn
    (fun s _ => (hd s).hasDerivWithinAt) h₀ hp 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [d,mul_one,sub_zero,dist_eq_norm] using h

end SingleControl.Signed
