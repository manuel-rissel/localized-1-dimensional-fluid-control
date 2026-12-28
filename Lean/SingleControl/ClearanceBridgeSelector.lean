module
public import SingleControl.ClearanceBridgeSelectorField

/-! # Clearance with smoothly varying scalar coefficients -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.TransportBridge SingleControl.SignedRealization
open SingleControl.ClearanceBridge.Playback (Execution)

variable {I : Law p} {ν L : ℝ} {v : A → Cut.Passage Ω} {l : Cut.Passage Ω}
  {C : A → ℝ → ℝ} {m : Cut.OutwardLift p Y} {u : C(K,A)} {B : K → ℝ → ℝ}

variable {P : List (A → Leg dom p Y I)} [CompactSpace A] [T2Space A]


/-- Each leg may vary through smooth selectors of the level or through
smooth arclength traces. The two kinds can be interleaved. -/
def ScalarFamily (G : A → Leg dom p Y I) : Prop :=
  Continuous (fun i => (G i).duration) ∧
    ((∃ f : A → ℝ → ℝ, (∀ i y, (G i).q y = I.φ y * f i (p.u y)) ∧
        (∀ i, ContDiff ℝ ∞ (f i)) ∧
        ∀ n, Continuous (fun q : A × ℝ => iteratedDeriv n (f q.1) q.2)) ∨
      ∀ n, Continuous (fun q : A × ℝ => iteratedDeriv n (G q.1).q q.2))

omit [CompactSpace A] [T2Space A] in
theorem ScalarFamily.family {G : A → Leg dom p Y I} (h : ScalarFamily G) : Family G := by
  rcases h with ⟨hd,⟨f,he,hf,hj⟩|hj⟩
  · exact Family.level hd he hf hj
  · exact Family.trace hd hj

/-- The physical inequalities and continuous choice hold in the
smooth scalar topology, even for arbitrary choices of extensions of
individual legs beyond the wall. -/
theorem clear_selectors (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hL : 0 < L) (hf : ∀ g ∈ P, ScalarFamily g)
    (hs : ∀ i, clear (Cut.initial m.flow (closure Ω) L) (atIndex P i))
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β : A → ℝ → ℝ, Timeline a T L η β ∧
      (∀ i, (∫ t in a..T, β i t) = -L ∧
        ∀ t ∈ Icc a T, (∫ s in a..t, β i s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K × A,Scalar Ω),
        (∀ k i G, ⇑(F k) =ᵐ[time T] G →
          Ends p I.φ ν T (X k).val G (B k) (reconstruction dom.curl_bijective (V (k,i))) ∧
          Ends p I.φ ν T (X k).val G (B k + β i) (reconstruction dom.curl_bijective (Z (k,i)))) ∧
        ∀ k i, (⇑(W (k,i)) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V (k,i) (run (atIndex P i) (m.flow.Φ (-L) x)))) ∧ ‖Z (k,i) - W (k,i)‖ < ε :=
  clear_strong hY m hL (fun g hg => (hf g hg).family) hs hν ha ht hη hε X F hB

end SingleControl.ClearanceBridge.Vary
