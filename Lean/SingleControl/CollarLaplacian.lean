module

public import SingleControl.CollarSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Laplacian in the arclength and inward depth variables
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 600000

variable {L δ R : ℝ} {Ω E : Set Plane} {f : Frame L} {F ψ : Plane → ℝ}
  {s d : ℝ}

def chartLaplacian (f : Frame L) (F : Plane → ℝ) (s d : ℝ) : ℝ :=
  f.mu s d * deriv (deriv fun t => F (t,d)) s + deriv (deriv fun t => F (s,t)) d +
  f.beta s d * deriv (fun t => F (t,d)) s + f.gamma s d * deriv (fun t => F (s,t)) d

theorem ds_pull (f : Frame L) (h : ContDiff ℝ ∞ ψ) (s d : ℝ) :
    deriv (fun t => ψ (f.chart t d)) s = fderiv ℝ ψ (f.chart s d) (f.J s d • f.T s) :=
  ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (f := fun x => f.chart x d) s (f.ds _ _)).deriv

theorem dd_pull (f : Frame L) (h : ContDiff ℝ ∞ ψ) (s d : ℝ) :
    deriv (fun t => ψ (f.chart s t)) d = fderiv ℝ ψ (f.chart s d) (-f.n s) :=
  ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt d (f.dd _ _)).deriv

theorem laplace_chart (f : Frame L) (h : ContDiff ℝ ∞ ψ) (hj : 0 < f.J s d) :
    laplace ψ (f.chart s d) = chartLaplacian f (ψ ∘ f.map) s d := by
  have hd := (h.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hs := ((hd _).hasFDerivAt.comp_hasDerivAt (f := fun x => f.chart x d) s
    (f.ds s d)).clm_apply (f.dss s d)
  have ht := ((hd _).hasFDerivAt.comp_hasDerivAt d (f.dd s d)).clm_apply
    (hasDerivAt_const d (-f.n s))
  simp only [Function.comp_apply] at hs ht
  unfold chartLaplacian
  change _ = f.mu s d * deriv (deriv fun t => ψ (f.chart t d)) s +
    deriv (deriv fun t => ψ (f.chart s t)) d +
    f.beta s d * deriv (fun t => ψ (f.chart t d)) s +
    f.gamma s d * deriv (fun t => ψ (f.chart s t)) d
  rw [funext (fun t => ds_pull f h t d),funext (fun t => dd_pull f h s t),hs.deriv,ht.deriv]
  simp only [Frame.mu,Frame.beta,Frame.gamma,laplace,Hess,← f.trace_identity _ s,
    map_smul,map_add,map_neg,neg_apply,smul_apply,smul_eq_mul,map_zero,add_zero]
  field_simp
  ring

namespace Band
variable (b : Band f Ω E δ R)
include b

theorem laplace_realize (h : Repeats L F) (hf : ContDiff ℝ ∞ F)
    (h₀ : ∀ s d, R/2 ≤ |d| → F (s,d) = 0)
    (s : ℝ) (hd : d ∈ Ioo 0 δ) :
    laplace (realize f R F) (f.chart s d) = chartLaplacian f F s d := by
  have hj := b.tube.regular s d ⟨hd.1.le,by linarith [hd.1,hd.2]⟩
  rw [laplace_chart f (b.smooth h hf h₀) hj]
  have hh {d : ℝ} := b.realize_inside (d := d) h (fun s d ht => h₀ s d ((half_lt_self b.positive).le.trans ht))
  have hc : (fun t => (realize f R F ∘ f.map) (t,d)) = fun t => F (t,d) :=
    funext (fun t => hh t hd)
  have he : (fun t => (realize f R F ∘ f.map) (s,t)) =ᶠ[𝓝 d] (fun t => F (s,t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hd] with t ht
    exact hh s ht
  rw [chartLaplacian,chartLaplacian,hc,he.deriv_eq,he.deriv.deriv_eq]

theorem laplace_core (h₀ : ∀ s d, R/2 ≤ |d| → F (s,d) = 0)
    {x : Plane} (hx : x ∈ E) : laplace (realize f R F) x = 0 := by
  have hh := (b.core_zero h₀ hx).fderiv (𝕜 := ℝ)
  simp [laplace,Hess,hh.fderiv_eq]

end Band
end SingleControl.CollarWave
