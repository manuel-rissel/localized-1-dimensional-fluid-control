module
public import SingleControl.Theorems.ZeroTraceSigned
public import SingleControl.Theorems.ZeroTraceBracket

/-! # The signed-trace extension of Theorem 8.1

The original profile may vanish identically. Each signed trace is available
separately in the physical velocity norm. No joint availability premise
or nonzero auxiliary trace is needed.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall SingleControl.TransportBridge
open SingleControl.ClearanceBridge.Vary.Common
open SingleControl.Theorems.ZeroTrace
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ}

/-- Both harmonic lifts are fixed before the choice of the original
profile, list of motions, parameter families, viscosity and tolerance. -/
theorem theorem_8_1_signed (dom : Domain Ω Γ) (p : Densities c) :
    ∃ Y : H Ω, ProfileLift p Y ∧ ∃ m : Cut.OutwardLift p Y,
    ∀ {φ : ℝ → ℝ}, Inlet.Trace c φ → ∀ {L : ℝ}, 0 < L →
    ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
      (P : List (A → Leg dom p Y φ)), (∀ g ∈ P, family g) →
    (∀ i, safe (Cut.initial m.flow (closure Ω) L) (atParam P i)) →
    ∀ {ν a T η ε : ℝ}, 0 < ν → 0 ≤ a → a < T → 0 < η → 0 < ε →
    ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) {B : K → ℝ → ℝ}, PriorFamily T a B →
    ∃ β : A → ℝ → ℝ, ClearanceBridge.Vary.Timeline a T L η β ∧ SmoothPassages a T L η β ∧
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
  exact mixed_transport ht hY m hL P hf hs hν ha hT hη hε X F hB

end SingleControl.Theorems
