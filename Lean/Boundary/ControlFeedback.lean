module

public import Boundary.Feedback
public import Boundary.BackgroundAction
public import Boundary.BackgroundForce

/-!
# Affine feedback from the two controls

After reconstruction, the mixed stresses act linearly on vorticity.
The remaining terms depend only on the controls and their derivatives.
Both parts are continuous in time and in the control parameter.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped ContDiff

variable {Ω Γ : Set Plane}

theorem Background.action (A : Background Ω) (h : Domain Ω Γ) : Nonempty (Action A) := by
  obtain ⟨M,N,L,hp⟩ := A.force h
  exact ⟨⟨M,N,L,hp⟩⟩

/-- On the interval starting at time `b`, the force induced by the lift
has the affine form required by the homogeneous boundary solver. -/
theorem Action.feedback {A B : Background Ω} (m : Action A) (n : Action B)
    (h : Domain Ω Γ) (ν b : ℝ) {P : Type*} [TopologicalSpace P]
    {α : ℝ → ℝ} {β : P → ℝ → ℝ} (ha : ContDiff ℝ ∞ α)
    (hb : Continuous (fun y : P × ℝ => β y.1 y.2))
    (hd : Continuous (fun y : P × ℝ => deriv (β y.1) y.2)) :
    ∃ d : Feedback Ω P, ∀ p t z, d.b p t + d.L p t z =
      m.load n ν (α (b+t)) (β p (b+t)) (deriv α (b+t)) (deriv (β p) (b+t)) (h.tangent z) := by
  let R := (X Ω).subtypeL.comp (reconstruction h.curl_bijective).toContinuousLinearMap
  have ht : Continuous (fun y : P × ℝ => b + y.2) := continuous_const.add continuous_snd
  have ca := ha.continuous.comp ht
  have cb := hb.comp (continuous_fst.prodMk ht)
  have cda := (ha.continuous_deriv (by simp)).comp ht
  have cdb := hd.comp (continuous_fst.prodMk ht)
  refine ⟨⟨fun p t => m.offset n ν (α (b+t)) (β p (b+t)) (deriv α (b+t)) (deriv (β p) (b+t)),
    fun p t => (m.mixed n (α (b+t)) (β p (b+t))).comp R, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · unfold Action.offset
    exact ((((ca.smul continuous_const).add (cb.smul continuous_const)).clm_apply
      ((ca.smul continuous_const).add (cb.smul continuous_const))).sub
      (((ca.smul continuous_const).add (cb.smul continuous_const)).const_smul ν)).sub
      ((cda.smul continuous_const).add (cdb.smul continuous_const))
  · unfold Action.mixed
    exact ((ca.smul continuous_const).add (cb.smul continuous_const)).clm_comp continuous_const

end LocalizedBoundary
