module
public import SingleControl.Theorems.Reflection
public import SingleControl.Theorems.PrimalWall
public import SingleControl.Theorems.PrimalTorusTheorem
public import SingleControl.Placement
public import SingleControl.PeriodicExtraNonlinear

/-! # Local C¹ observations for the three explicit control laws

The profiles are fixed before the data. Both choices in the bounded case
use the same neighbourhood, target and observations. The flux restriction
and support in a prescribed final interval are retained.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory
open scoped Topology ContDiff

section Bounded
open LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl

open Interior in
/-- Theorem 2.1 for a translated three-vortex profile. -/
theorem theorem_2_1 {Ω ω₀ : Set Plane} {z : Plane} {a : ℝ} (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω₀)
    {ν T b ε : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hε : 0 < ε)
    {x : H Ω} (hx : Orthogonal Ω x) {F : ℝ → H Ω}
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {k : ℕ} (G : X Ω → EuclideanSpace ℝ (Fin k)) (v : X Ω)
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v) (hG : ContDiffOn ℝ 1 G U)
    (hs : Function.Surjective (fderiv ℝ G v)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Solves Ω ν T x (fun t => F t + α t • field Ω ha z) y ∧
        y ∈ U ∧ ‖y - v‖ < ε ∧ G y = G v :=
  PrimalWall.theorem_2_1 d hsub ha hω hν hb hbt hε hx hf G v hU hG hs

/-- The two assertions of the introductory main theorem. The boundary
law is obtained by applying the integral criterion with the inlet as trace. -/
theorem main_theorem {Ω Γ ω₀ : Set Plane} (dom : Domain Ω Γ)
    {c : Arcs Ω Γ} (p : Densities c)
    (hsub : ω₀ ⊆ Ω) {z : Plane} {a : ℝ} (ha : 0 < a)
    (hω : Interior.ClosedDisk z (3*a) ⊆ ω₀)
    {ν T b ε ζ : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    {x : H Ω} (hx : Interior.Orthogonal Ω x) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (v : X Ω)
    {k : ℕ} (hk : 1 ≤ k) (G : X Ω → EuclideanSpace ℝ (Fin k))
    {U : Set (X Ω)} (hU : U ∈ 𝓝 v)
    (hG : ContDiffOn ℝ 1 G U) (hs : Function.Surjective (fderiv ℝ G v)) :
    (∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • Interior.field Ω ha z) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) ∧
    (∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) := by
  have d : Interior.SmoothDomain Ω :=
    ⟨dom.isOpen, dom.bounded, dom.nonempty, dom.simplyConnected, dom.smooth⟩
  have hx' := (Interior.orthogonal_iff d x).mp hx
  exact ⟨theorem_2_1 d hsub ha hω hν hb ht hε hx hF G v hU hG hs,
    theorem_2_2 Ω Γ dom c p ν T b ε ζ hν hb ht hε hζ x hx' F hF k hk G v U hU hG hs⟩

/-- Choose one fixed pair of profiles in the accessible sets before
quantifying over viscosity, time, data and local observations. -/
theorem localized_profiles {Ω Γ ω₀ : Set Plane} (dom : Domain Ω Γ)
    (ho : IsOpen ω₀) (hn : ω₀.Nonempty) (hsub : ω₀ ⊆ Ω) :
    ∃ (z : Plane) (a : ℝ) (ha : 0 < a), Interior.ClosedDisk z (3*a) ⊆ ω₀ ∧
    ∃ (c : Arcs Ω Γ) (p : Densities c), p = Wall.standardDensities c ∧
    ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ x : H Ω, Interior.Orthogonal Ω x → ∀ F : ℝ → H Ω,
    MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ v : X Ω, ∀ k : ℕ, 1 ≤ k → ∀ G : X Ω → EuclideanSpace ℝ (Fin k),
    ∀ U ∈ 𝓝 v, ContDiffOn ℝ 1 G U → Function.Surjective (fderiv ℝ G v) →
    (∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Interior.Solves Ω ν T x (fun t => F t + α t • Interior.field Ω ha z) y ∧
        y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) ∧
    (∃ (α : ℝ → ℝ) (u : Wall.Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v) := by
  obtain ⟨z, a, ha, hw⟩ := Interior.choose_scale ho hn
  obtain ⟨c⟩ := Wall.choose_arcs dom
  refine ⟨z, a, ha, hw, c, Wall.standardDensities c, rfl, ?_⟩
  intro ν T b ε ζ hν hb ht hε hζ x hx F hF v k hk G U hU hG hs
  exact main_theorem dom _ hsub ha hw hν hb ht hε hζ hx hF v hk G hU hG hs

end Bounded

section Torus
open FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (forget)
open Planar.Periodic (V)
open SingleControl.PeriodicExtra
open SingleControl.Periodic (StrongSolution)

variable {r k : ℕ} {ν T b ε : ℝ} {x : L2} {f : ℝ → L2}
  {e : ℂ ≃ₗᵢ[ℝ] ℂ} {W : C(Torus, Plane)} {z : Plane} {a : ℝ}

/-- Theorem 2.3 in any orthogonal flat chart, including order zero.
Surjectivity is tested only on the subspace of mean-zero variations.
The identity for the whole mean path is retained. -/
theorem theorem_2_3 (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula e W z a)
    (hν : 0 < ν) (hb : 0 ≤ b) (hT : b < T) (hε : 0 < ε)
    (hx : Velocity x) (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    {U : Set (V r)} (hU : U ∈ 𝓝 v) (G : V r → Fin k → ℝ) (hG : ContDiffOn ℝ 1 G U)
    (hs : ∀ y : Fin k → ℝ, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ G v w = y) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, StrongSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
        (∀ t ∈ Icc 0 T, mean (u t) = mean x + ∫ s in (0:ℝ)..t, mean (f s)) ∧
        ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧ hsNorm r (u T - forget r v.val) < ε ∧
          G y = G v :=
  PrimalTorus.theorem_2_3 ha hi hw hν hb hT hε hx hf hr v hv hU G hG hs

end Torus
end SingleControl.Theorems
