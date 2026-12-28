module
public import SingleControl.ClearanceBridgeVaryPhysical

/-! # Continuous cleared transport for compact families of fields and durations -/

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

/-- The parameter of the field list may itself depend on the parameter
of the data. The appended family depends on the former alone. -/
theorem continuous_cleared (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hL : 0 < L) (hf : ∀ g ∈ P, Family g)
    (hs : ∀ i, clear (Cut.initial m.flow (closure Ω) L) (atIndex P i))
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (u : C(K,A)) (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β : A → ℝ → ℝ, Timeline a T L η β ∧
      (∀ i, (∫ t in a..T, β i t) = -L ∧
        ∀ t ∈ Icc a T, (∫ s in a..t, β i s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K,Scalar Ω),
        Response dom p I.φ ν T X F B V ∧
        Response dom p I.φ ν T X F (fun k => B k + β (u k)) Z ∧
        ∀ k, (⇑(W k) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V k (run (atIndex P (u k)) (m.flow.Φ (-L) x)))) ∧ ‖Z k - W k‖ < ε := by
  obtain ⟨v,hv,hw,hst,h⟩ := execute hY m hL hf hs
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := Execute.viscosity h hst u hY I.trace I.nonzero hν ha ht hη hε X F hB
  exact ⟨β,hβ,fun i => totals (hβ.valid i).toWindow ha,V,Z,
    ⟨_,hst u V⟩,hV,hZ,fun k =>
      ⟨pull_formula m L _ (hv (u k)) (hw (u k)) _,hc k⟩⟩

/-- A single continuous family of appended signals for every combination
of the field parameter and the independently varying data and earlier
signals. The fields are read backward starting at the last cut. -/
theorem clear_strong (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hL : 0 < L) (hf : ∀ g ∈ P, Family g)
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
          (fun x => V (k,i) (run (atIndex P i) (m.flow.Φ (-L) x)))) ∧ ‖Z (k,i) - W (k,i)‖ < ε := by
  have hB' : Prior T a (fun k : K × A => B k.1) := by
    obtain ⟨J,hJ⟩ := hB.background
    exact ⟨⟨J,fun k => hJ.valid k.1,hJ.compact,hJ.inner,fun k => hJ.common k.1,
      fun n => (hJ.joint n).comp (continuous_fst.fst.prodMk continuous_snd)⟩,
      fun k => hB.off k.1⟩
  obtain ⟨β,hβ,hint,V,Z,W,hV,hZ,hw⟩ := continuous_cleared hY m hL hf hs hν ha ht hη hε
    (⟨Prod.snd,continuous_snd⟩ : C(K × A,A))
    ⟨fun k => X k.1,X.continuous.comp continuous_fst⟩
    ⟨fun k => F k.1,F.continuous.comp continuous_fst⟩ hB'
  exact ⟨β,hβ,hint,V,Z,W,fun k i G hG => ⟨hV (k,i) G hG,hZ (k,i) G hG⟩,
    fun k i => hw (k,i)⟩

end SingleControl.ClearanceBridge.Vary
