module
public import SingleControl.Theorems.RangeCore
public import SingleControl.Theorems.ObservableDisk
public import SingleControl.Theorems.Main

/-! # Dependent linear observations in the bounded domain

The interior, boundary and combined conclusions are derived directly from
the corresponding nonlinear theorems, with unchanged controls and bounds.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RangeReduction

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open Planar.Interior.AngularExample (angularVelocity)
open scoped ContDiff Topology

variable {Ω Γ ω₀ : Set Plane} {k : ℕ}

theorem bounded_test (dom : Domain Ω Γ) (v : X Ω)
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ G : X Ω → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 G ∧ Function.Surjective (fderiv ℝ G v) ∧
      ∀ y, G y = G v → L y = L v := by
  obtain ⟨n,hn,A,hs,he⟩ := reduce (ContinuousLinearMap.id ℝ (X Ω)) L (fun _ => rfl)
    (w := angularVelocity dom) rfl (Observable.rotation_ne_zero dom)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let B := e.toContinuousLinearMap.comp A
  refine ⟨n,hn,fun y => B (y-v),(recentered B v).1,?_,fun y h => he y v rfl (e.injective h)⟩
  rw [(recentered B v).2]
  intro z
  obtain ⟨x,_,hx⟩ := hs (e.symm z)
  exact ⟨x,(congrArg e hx).trans (e.apply_symm_apply z)⟩

theorem interior_linear (d : Interior.SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    {z : Plane} {a : ℝ} (ha : 0 < a) (hω : Interior.ClosedDisk z (3*a) ⊆ ω₀)
    {ν T b ε : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε)
    {x : H Ω} (hx : Interior.Orthogonal Ω x) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (v : X Ω)
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v) (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • Interior.field Ω ha z) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ L y = L v := by
  obtain ⟨_,_,G,hg,hs,he⟩ := bounded_test d.wall v L
  obtain ⟨α,hα,hc,hw,y,hy,hu,hd,hm⟩ :=
    theorem_2_1 d hsub ha hω hν hb ht hε hx hF G v hU hg.contDiffOn hs
  exact ⟨α,hα,hc,hw,y,hy,hu,hd,he y hm⟩

theorem boundary_linear (dom : Domain Ω Γ) {c : Arcs Ω Γ} (p : Densities c)
    {ν T b ε ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    {x : H Ω} (hx : x ∈ Solenoidal Ω) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (v : X Ω)
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v) (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧ L y = L v := by
  obtain ⟨n,hn,G,hg,hs,he⟩ := bounded_test dom v L
  obtain ⟨α,u,y,hα,hc,hw,h0,hb',hi,hf,hu,hd,hm⟩ := theorem_2_2 Ω Γ dom c p
    ν T b ε ζ hν hb ht hε hζ x hx F hF n hn G v U hU hg.contDiffOn hs
  exact ⟨α,u,y,hα,hc,hw,h0,hb',hi,hf,hu,hd,he y hm⟩

theorem main_linear (dom : Domain Ω Γ) {c : Arcs Ω Γ} (p : Densities c)
    (hsub : ω₀ ⊆ Ω) {z : Plane} {a : ℝ} (ha : 0 < a)
    (hω : Interior.ClosedDisk z (3*a) ⊆ ω₀)
    {ν T b ε ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    {x : H Ω} (hx : Interior.Orthogonal Ω x) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (v : X Ω)
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v) (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    (∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • Interior.field Ω ha z) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ L y = L v) ∧
    (∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧ L y = L v) := by
  obtain ⟨_,hn,G,hg,hs,he⟩ := bounded_test dom v L
  obtain ⟨⟨α,hα,hc,hw,y,hy,hu,hd,hm⟩,⟨β,u,w,hβ,hc',hw',h0,hb',hi,hf,hu',hd',hm'⟩⟩ :=
    SingleControl.Theorems.main_theorem dom p hsub ha hω hν hb ht hε hζ hx hF v hn G hU hg.contDiffOn hs
  exact ⟨⟨α,hα,hc,hw,y,hy,hu,hd,he y hm⟩,
    ⟨β,u,w,hβ,hc',hw',h0,hb',hi,hf,hu',hd',he w hm'⟩⟩

end SingleControl.Theorems.RangeReduction
