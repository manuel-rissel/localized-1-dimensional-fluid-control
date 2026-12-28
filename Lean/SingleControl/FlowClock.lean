module
public import Planar.InteriorProof.TransportWall
public import SingleControl.AverageMotion
import Mathlib.Tactic.Ring

/-! # A clock for compactly supported Hamiltonian motions -/
@[expose] public noncomputable section
namespace SingleControl.Hamilton
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter MeasureTheory
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {ψ : Plane → ℝ}

/-- A known parametrized trajectory is the trajectory of the autonomous
flow after the indicated change of clock. The clock need not be monotone. -/
theorem follow (g : Extension.Flow (closure Ω) ψ) {z : ℝ → Plane} {T v : ℝ → ℝ}
    (ht : ∀ t, HasDerivAt T (v t) t)
    (hz : ∀ t, HasDerivAt z (v t • g.Z (z t)) t) (a b : ℝ) :
    g.Φ (T b - T a) (z a) = z b := by
  let f := fun t => g.Φ (-T t) (z t)
  have h (t : ℝ) : HasDerivAt f 0 t := by
    let u (s : ℝ) := g.Φ (T s - T t) (z t)
    have hu : HasDerivAt u (v t • g.Z (z t)) t := by
      have he := (g.curve (z t) (T t - T t)).scomp t ((ht t).sub_const (T t))
      simp only [sub_self,g.identity,Function.comp_def] at he
      exact he
    let F (p : ℝ × Plane) := g.Φ p.1 p.2
    have hF := (g.joint.differentiable (by simp) (-T t,z t)).hasFDerivAt
    have hU := ((ht t).neg.prodMk hu)
    have h₀ : u t = z t := by simp [u,g.identity]
    have hF' := hF
    rw [← h₀] at hF'
    have h₁ := hF'.comp_hasDerivAt t hU
    have hc : HasDerivAt (fun s => g.Φ (-T s) (u s)) 0 t := by
      have he : (fun s => g.Φ (-T s) (u s)) = fun _ => g.Φ (-T t) (z t) := by
        ext s : 1
        rw [show u s = g.Φ (T s - T t) (z t) from rfl,← g.group]
        congr 2
        ring
      rw [he]
      exact hasDerivAt_const _ _
    have he := h₁.unique hc
    rw [h₀] at he
    have h₂ := hF.comp_hasDerivAt t ((ht t).neg.prodMk (hz t))
    rw [he] at h₂
    exact h₂
  have he := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) a b
  have he' := congrArg (g.Φ (T b)) he
  simp only [f,← g.group,add_neg_cancel,g.identity] at he'
  exact he'

theorem stationary (g : Extension.Flow (closure Ω) ψ) {x : Plane}
    (hx : g.Z x = 0) (t : ℝ) : g.Φ t x = x := by
  simpa using follow (z := fun _ => x) g (fun s => hasDerivAt_id' s)
    (fun s => by simpa [hx] using hasDerivAt_const s x) 0 t

end SingleControl.Hamilton
