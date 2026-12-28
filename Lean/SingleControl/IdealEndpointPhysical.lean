module
public import SingleControl.IdealEndpointTracks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A sufficient physical realization criterion for the actual endpoint theorem -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

open Planar.Approximation
variable {dom : Domain Ω Γ} {W : Set (TestSpace Ω)}


open Planar.ArcControl SingleControl.Inlet
variable {c : Arcs Ω Γ} {m : Densities c} {φ : ℝ → ℝ}
  {data : Set (H Ω × (ℝ → H Ω))}

/-- Identify force representatives with their classes in the data set. -/
def Covers (P : Set (Data Ω T)) (data : Set (H Ω × (ℝ → H Ω))) : Prop :=
  ∀ d ∈ data, ∃ p ∈ P, p.1.val = d.1 ∧ ⇑p.2 =ᵐ[volume.restrict (Icc 0 T)] d.2

/-- A physical implementation. The actual signal has zero integral
and acts in both wall identities. The trajectory has to meet the
tolerances of the intermediate stages. -/
def TestPlan.Implemented (u : TestPlan dom ψ P W b η ε) (m : Densities c) (φ : ℝ → ℝ) :=
  ∃ A : W → ℝ → ℝ, Wall.Family W T b η A ∧
    ∀ p ∈ P, ∀ F : ℝ → H Ω, (⇑p.2 =ᵐ[volume.restrict (Icc 0 T)] F) →
      ∃ U : C(W,X Ω), ∀ y, Wall.Ends m φ 1 T p.1.val F (A y) (U y) ∧
        u.run.follows p (u.lift y) (U y)

theorem TestPlan.implemented_of_all (u : TestPlan dom ψ P W b η ε) (hW : IsCompact W)
    (hφ : Trace c φ) (hne : ∃ z, φ z ≠ 0) (hb : 0 ≤ b) (hbt : b < T)
    {A : W → ℝ → ℝ} (hA : Wall.Family W T b η A)
    (h : ∀ p ∈ P, ∀ F : ℝ → H Ω, (⇑p.2 =ᵐ[volume.restrict (Icc 0 T)] F) →
      ∀ y v, Wall.Ends m φ 1 T p.1.val F (A y) v → u.run.follows p (u.lift y) v) :
    u.Implemented m φ := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  refine ⟨A,hA,?_⟩
  intro p hp F hF
  have hf := ((Lp.memLp p.2).ae_eq hF).mono_measure
    (Measure.restrict_mono_set _ Ioo_subset_Icc_self)
  obtain ⟨U,hU⟩ := hA.endpoints dom m hφ hne zero_lt_one hb hbt p.1.property hf
  exact ⟨U,fun y => ⟨hU y,h p hp F hF _ _ (hU y)⟩⟩

/-- Conditional last step for viscosity one. The last hypothesis asks
for physical controls realizing the plan, with no final error bound. -/
theorem steer_tests_of_realization (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x) (hm : ∃ x ∈ frontier Ω, ψ x ≠ 0)
    (hb : 0 ≤ b) (hbt : b < T) (hc : IsCompact P) (hD : Covers P data)
    (hη : 0 < η)
    (hr : ∀ W, TestSet W → ∀ ε > 0, ∀ u : TestPlan dom ψ P W b η ε, u.Implemented m φ) :
    Wall.SteerTests dom m φ 1 T b η data := by
  intro W hW ε he
  obtain ⟨u⟩ := plan_tests dom hψ hn hm hb hbt hc hW hη (half_pos he)
  obtain ⟨A,hA,h⟩ := hr W hW _ (half_pos he) u
  refine ⟨A,hA,ε/2,half_lt_self he,?_⟩
  intro d hd
  obtain ⟨p,hp,hx,hF⟩ := hD d hd
  obtain ⟨U,hU⟩ := h p hp d.2 hF
  exact ⟨U,fun y => hx ▸ (hU y).1,fun y => (u.follows_close hψ hp (hU y).2).le⟩

end SingleControl.Injection
