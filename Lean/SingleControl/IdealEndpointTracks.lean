module
public import SingleControl.IdealEndpointContinuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The error tolerances sufficient for realization by a physical trajectory -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {L : E →ₗ[ℝ] Scalar Ω} {dom : Domain Ω Γ}


variable {p : Data Ω T} {y : E} {v : X Ω}

/-- A trajectory meeting the stage tolerances. The final free gap is
allowed to be shortened by the operation. There is no target-distance
inequality in this predicate. -/
def Plan.follows (u : Plan dom ψ P W L a η ε) (p : Data Ω T) (y : E) (v : X Ω) : Prop :=
  ∃ x, u.aux.pre.ends p x ∧ ∃ z, u.wall p y x z ∧
    ∃ x' : Scalar Ω, ‖x'-z (u.r^2)‖ ≤ u.aux.θ ∧
    ∃ w : Solenoidal Ω, ‖w-u.update x'‖ < u.ζ/2 ∧ ∃ s ∈ Ico 0 u.ζ,
      ∃ q, u.last p s w q ∧ v = reconstruction dom.curl_bijective q

theorem Plan.ideal_follows (u : Plan dom ψ P W L a η ε) (h : u.ideal p y v) :
    u.follows p y v := by
  obtain ⟨x,hx,z,hz,q,hq,hv⟩ := h
  exact ⟨x,Preparation.exact_ends hx,z,hz,z (u.r^2),by simpa using u.aux.tolerance.le,
    u.update (z (u.r^2)),by simpa using half_pos u.margin.1,0,⟨le_rfl,u.margin.1⟩,q,hq,hv⟩

theorem Plan.follows_close (u : Plan dom ψ P W L a η ε) (hψ : ContDiff ℝ ∞ ψ)
    (hp : p ∈ P) (hy : y ∈ W) (h : u.follows p y v) :
    ‖v-reconstruction dom.curl_bijective (L y)‖ < ε := by
  obtain ⟨x,hx,z,hz,x',hx',w,hw,s,hs,q,hq,rfl⟩ := h
  obtain ⟨z',hz',hr⟩ := u.robust hp hy hx
  rw [u.wall_unique hψ hz hz'] at hx'
  exact (hr x' hx' w hw s hs).2 q hq

theorem TestPlan.follows_close {W : Set (TestSpace Ω)} (u : TestPlan dom ψ P W b η ε)
    (hψ : ContDiff ℝ ∞ ψ) (hp : p ∈ P) {y : W}
    (h : u.run.follows p (u.lift y) v) : ‖v-Wall.testVelocity dom y.val‖ < ε := by
  rw [← u.target]
  exact u.run.follows_close hψ hp (mem_range_self y) h

end SingleControl.Injection
