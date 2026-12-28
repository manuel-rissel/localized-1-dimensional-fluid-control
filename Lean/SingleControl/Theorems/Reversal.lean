module
public import SingleControl.Theorems.PriorTheorem
public import SingleControl.LastCutEffective
public import SingleControl.ConeScalarInput

/-! # The outflow construction with the lift chosen from the domain and flux -/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall SingleControl.TransportBridge
open SingleControl.Reversal SingleControl.ClearanceBridge
open scoped Topology ContDiff
open LevelLeg Vary.Common

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}

/-- No harmonic lifts are needed as input. Both are selected before
the compact families, elementary fields, physical data and tolerances.
The safety test uses the flow of the selected outward field. -/
theorem theorem_8_1 (dom : Domain Ω Γ) (p : Densities c) :
    ∃ Y : H Ω, ProfileLift p Y ∧ ∃ m : Cut.OutwardLift p Y,
    ∀ {φ : ℝ → ℝ}, Inlet.Trace c φ → ∀ {L : ℝ}, 0 < L →
    ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
      (P : List (A → LevelLeg p φ)), (∀ g ∈ P, LevelLeg.family g) →
    (∀ i, safe (Cut.initial m.flow (closure Ω) L) (atParam P i)) →
    ∀ {ν a T η ε : ℝ}, 0 < ν → 0 ≤ a → a < T → 0 < η → 0 < ε →
    ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) {B : K → ℝ → ℝ}, PriorFamily T a B →
    ∃ β : A → ℝ → ℝ, Vary.Timeline a T L η β ∧ SmoothPassages a T L η β ∧
      (∀ i, (∫ t in a..T, β i t) = -L ∧
        ∀ t ∈ Icc a T, (∫ s in a..t, β i s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K × A,Scalar Ω),
        (∀ k i G, ⇑(F k) =ᵐ[time T] G →
          Ends p φ ν T (X k).val G (B k) (reconstruction dom.curl_bijective (V (k,i))) ∧
          Ends p φ ν T (X k).val G (B k + β i) (reconstruction dom.curl_bijective (Z (k,i)))) ∧
        ∀ k i, (⇑(W (k,i)) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V (k,i) (follow (atParam P i) (m.flow.Φ (-L) x)))) ∧ ‖Z (k,i) - W (k,i)‖ < ε := by
  obtain ⟨Y,hY⟩ := harmonic_lift dom p
  obtain ⟨m,_⟩ := Cut.effective_cut dom hY
  refine ⟨Y,hY,m,?_⟩
  intro φ ht L hL A _ _ _ P hf hs ν a T η ε hν ha hT hη hε K _ _ _ X F B hB
  exact theorem_8_1_prior dom ht hY m hL P hf hs hν ha hT hη hε X F hB

end SingleControl.Theorems
