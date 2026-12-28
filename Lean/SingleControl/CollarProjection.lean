module

public import SingleControl.CollarSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Smooth global coordinates for the lifted phase, depth and frozen parameters
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word

variable {L R δ : ℝ} {Ω E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L}

/-- Global smooth extensions prevent angular seams in the comparison
with the model, even when the branch crosses the arclength origin. -/
structure Projection (w : Wall L U) (z : Scale L) (f : Frame L) (R : ℝ) where
  P : Plane → Plane
  B : Plane → Plane
  smP : ContDiff ℝ ∞ P
  smB : ContDiff ℝ ∞ B
  phase : ∀ s d, |d| < R/4 → P (f.chart s d) = (w.q s,z.ρ s*d)
  slow : ∀ s d, |d| < R/4 → B (f.chart s d) = (w.φ s * deriv w.q s * z.ρ s,w.q s)

theorem projection_exists (b : Band f Ω E δ R) (w : Wall L U) (z : Scale L) :
    Nonempty (Projection w z f R) := by
  obtain ⟨χ⟩ := b.cutoff
  have h (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (he : Function.Periodic p L)
      (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
      ∃ F : Plane → ℝ, ContDiff ℝ ∞ F ∧ ∀ s d, |d| < R/4 → F (f.chart s d) = p s * g d := by
    let H : Plane → ℝ := fun y => p y.1 * g y.2 * χ.χ y.2
    have hr : Repeats L H := fun d s => by simp only [H,he s]
    have hf : ContDiff ℝ ∞ H := ((hp.comp contDiff_fst).mul
      (hg.comp contDiff_snd)).mul (χ.smooth.comp contDiff_snd)
    have ho : ∀ s d, R/2 ≤ |d| → H (s,d) = 0 := fun s d hd => by simp [H,χ.off d hd]
    refine ⟨realize f R H,b.smooth hr hf ho,?_⟩
    intro s d hd
    rw [b.realize_chart hr s (hd.trans (by linarith [b.positive]))]
    simp [H,χ.one d hd.le]
  obtain ⟨Q,hQ,eQ⟩ := h w.q w.smooth_q w.repeat_q (fun _ => 1) contDiff_const
  obtain ⟨D,hD,eD⟩ := h z.ρ z.smooth z.period id contDiff_id
  obtain ⟨W,hW,eW⟩ := h (fun s => w.φ s * deriv w.q s * z.ρ s)
    ((w.smooth_φ.mul (smooth_deriv w.smooth_q)).mul z.smooth)
    (fun s => by simp only [w.repeat_φ s,periodic_deriv w.repeat_q s,z.period s])
    (fun _ => 1) contDiff_const
  exact ⟨fun x => (Q x,D x),fun x => (W x,Q x),hQ.prodMk hD,hW.prodMk hQ,
    fun s d hd => by simp [eQ s d hd,eD s d hd],
    fun s d hd => by simp [eW s d hd,eQ s d hd]⟩

namespace Projection
variable (p : Projection w z f R)

def scaled (h : ℝ) (x : Plane) := h⁻¹ • p.P x

theorem scale_chart (h s d : ℝ) (hd : |d| < R/4) :
    p.scaled h (f.chart s d) = (w.q s/h,z.ρ s*d/h) := by
  rw [scaled,p.phase s d hd]
  simp [div_eq_inv_mul]

theorem scale_exact {K : Set ℝ} (hk : w.Matches z K) (h s d : ℝ)
    (hs : w.q s ∈ K) (hd : |d| < R/4) :
    p.scaled h (f.chart s d) = w.location h s d ∧ p.B (f.chart s d) = w.frozen s := by
  rw [p.scale_chart h s d hd,p.slow s d hd,hk s hs]
  exact ⟨rfl,rfl⟩

theorem tangent (s d : ℝ) (hd : |d| < R/4) :
    fderiv ℝ p.P (f.chart s d) (f.J s d • f.T s) = (deriv w.q s,deriv z.ρ s*d) := by
  have h₁ := (p.smP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (f := fun x => f.chart x d) s (f.ds _ _)
  have h₂ := (dh w.smooth_q s).prodMk ((dh z.smooth s).mul_const d)
  exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall (fun x => p.phase x d hd)))

theorem normal (s d : ℝ) (hd : |d| < R/4) :
    fderiv ℝ p.P (f.chart s d) (-f.n s) = (0,z.ρ s) := by
  have h₁ := (p.smP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt d (f.dd s d)
  have h₂ := (hasDerivAt_const d (w.q s)).prodMk ((hasDerivAt_id' d).const_mul (z.ρ s))
  rw [mul_one] at h₂
  apply h₁.unique
  apply h₂.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hd)] with x hx
  exact p.phase s x hx

end Projection
end SingleControl.CollarWave
