module
public import SingleControl.Theorems.ObservableRank
public import SingleControl.MainTheorem

/-! # Simultaneous physical matching by either one-profile control law

The first pair is linear and permits dependent components. For the second
pair the target excludes exactly the rigid rotations. Both versions allow
a prescribed terminal window and the two flux bounds for the boundary law.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Observable

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open Planar.Interior (diskAt)
open Planar.Interior.AngularExample (angularVelocity)
open scoped Topology ContDiff

variable {Ω Γ ω₀ : Set Plane}

theorem linear_pair_control (dom : Domain Ω Γ)
    {c : Arcs Ω Γ} (p : Densities c)
    (hsub : ω₀ ⊆ Ω) {z : Plane} {a : ℝ} (ha : 0 < a)
    (hω : Interior.ClosedDisk z (3*a) ⊆ ω₀)
    {ν T b ε ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    {x : H Ω} (hx : Interior.Orthogonal Ω x) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (v : X Ω)
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v) {D E : Set Plane} (hD : D ⊆ Ω) (hE : E ⊆ Ω) :
    (∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • Interior.field Ω ha z) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ circulation D y = circulation D v ∧ momentum E y = momentum E v) ∧
    (∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧
        circulation D y = circulation D v ∧ momentum E y = momentum E v) := by
  let L : X Ω →L[ℝ] Vec := vectorEquiv.toContinuousLinearMap.comp
    ((circulationL dom.bounded D).prod (momentumL dom.bounded E))
  have he (u : X Ω) : L u = vectorEquiv (circulation D u, momentum E u) := by
    change vectorEquiv (circulationL dom.bounded D u, momentumL dom.bounded E u) = _
    rw [(circulation_linear dom.bounded hD u).2, (momentum_linear dom.bounded hE u).2]
  simpa only [he, vectorEquiv.injective.eq_iff, Prod.mk.injEq] using
    main_theorem dom p hsub ha hω hν hb ht hε hζ hx hF v (by decide : 1 ≤ 2)
      L hU (Or.inl ⟨L, Set.eqOn_refl _ _⟩)

theorem joint_control (dom : Domain Ω Γ) (ho : diskAt Ω 0)
    {c : Arcs Ω Γ} (p : Densities c)
    (hsub : ω₀ ⊆ Ω) {z : Plane} {a : ℝ} (ha : 0 < a)
    (hω : Interior.ClosedDisk z (3*a) ⊆ ω₀)
    {ν T b ε ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    {x : H Ω} (hx : Interior.Orthogonal Ω x) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (v : X Ω)
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v) (hv : ∀ s : ℝ, v ≠ s • angularVelocity dom) :
    (∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • Interior.field Ω ha z) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ momentum Ω y = momentum Ω v ∧ kinetic Ω y = kinetic Ω v) ∧
    (∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧
        momentum Ω y = momentum Ω v ∧ kinetic Ω y = kinetic Ω v) := by
  simpa only [joint_eq_iff] using
    main_theorem dom p hsub ha hω hν hb ht hε hζ hx hF v (by decide : 1 ≤ 2)
      joint hU (Or.inr ⟨((joint_smooth dom.bounded).of_le (by simp)).contDiffOn,
        (joint_onto_iff dom ho v).mpr hv⟩)

end SingleControl.Theorems.Observable
