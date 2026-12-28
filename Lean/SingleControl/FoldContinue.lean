module
public import SingleControl.FoldRoom
public import SingleControl.FoldPunctured
public import SingleControl.FoldFlux
import Mathlib.Analysis.Analytic.Constructions

/-! # Continuing a signed Green sum around its finitely many poles -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Tied FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

theorem Move.analytic (S : Move) (x : Plane) : AnalyticAt ℝ S.act x :=
  (S.L.analyticAt x).add analyticAt_const

theorem continue_sum {Q : Placement F} (r : Room Q) {G : Plane → ℝ} {z : Plane}
    (P : Pole.Green Ω z G) (_hz : z ∈ Ω)
    (h : ∃ U : Set Plane, IsOpen U ∧ U.Nonempty ∧ U ⊆ r.D ∧
      ∀ x ∈ U, (∀ j, (Q.S j).act x ≠ z) ∧ (∑ j, F.e j * G ((Q.S j).act x)) = 0) :
    ∀ x ∈ r.D, (∀ j, (Q.S j).act x ≠ z) → (∑ j, F.e j * G ((Q.S j).act x)) = 0 := by
  let K := range (fun j => (Q.S j).inv z)
  have hK (x : Plane) : x ∉ K ↔ ∀ j, (Q.S j).act x ≠ z := by
    constructor
    · intro hx j he
      exact hx ⟨j,by rw [← he]; exact (Q.S j).left x⟩
    · rintro hn ⟨j,rfl⟩
      exact hn j ((Q.S j).right z)
  have hg : AnalyticOnNhd ℝ G (Ω \ {z}) := by
    refine analyticOnNhd_of_coordinateLaplacian_zero (dom.isOpen.sdiff isClosed_singleton)
      ((P.smooth.of_le (by simp)).mono (fun _ hx => hx.2)) ?_
    exact fun y hy => P.harmonic y hy.1 hy.2
  let H (x : Plane) := ∑ j, F.e j * G ((Q.S j).act x)
  have ha : AnalyticOnNhd ℝ H (r.D \ K) := by
    intro x hx
    refine Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_
    exact (hg _ ⟨r.maps j hx.1,(hK x).mp hx.2 j⟩).comp ((Q.S j).analytic x)
  obtain ⟨U,ho,⟨x₀,h₀⟩,hi,he⟩ := h
  have h₁ : x₀ ∈ r.D \ K := ⟨hi h₀,(hK x₀).mpr (he x₀ h₀).1⟩
  have h₂ : H =ᶠ[𝓝 x₀] fun _ => 0 :=
    (ho.eventually_mem h₀).mono fun y hy => (he y hy).2
  have hc : IsPreconnected (r.D \ K) :=
    punctured r.openD r.conn (finite_range _)
  have hz' := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc h₁ h₂
  exact fun x hx hn => hz' ⟨hx,(hK x).mpr hn⟩

end SingleControl.Fold
