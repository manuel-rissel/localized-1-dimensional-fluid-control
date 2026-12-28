module
public import SingleControl.ClearanceBridgePhysical
public import SingleControl.TransportBridgeHamilton

/-! # The cleared transport formula at a prescribed time -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

variable {P : List (Probe I × ℝ)} {B : K → ℝ → ℝ}

theorem primitive (h : Window a T L η β) (ha : 0 ≤ a) (t : ℝ) :
    (∫ s in a..t, β s) = Pulse.primitive β t := by
  have hc := h.piece.smooth.continuous
  have hz := h.piece.prior ha le_rfl
  unfold Pulse.primitive at *
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a _),hz,zero_add]

/-- Explicit lower and upper bounds for the whole appended signal.
The estimates are relative to the left endpoint of the prescribed interval. -/
theorem totals (h : Window a T L η β) (ha : 0 ≤ a) :
    (∫ t in a..T, β t) = -L ∧
    ∀ t ∈ Icc a T, (∫ s in a..t, β s) ∈ Icc (-L-η) η := by
  refine ⟨(primitive h ha _).trans h.piece.total,?_⟩
  intro t ht
  have ht' := Icc_subset_Icc_left ha ht
  rw [primitive h ha]
  refine ⟨?_,h.upper _ ht'⟩
  have hb := (abs_le.mp (h.piece.bound _ ht')).1
  rwa [neg_add_rev,add_comm,← sub_eq_add_neg] at hb

/-- The active region is exactly the forward image of the retained open
region. Evaluation first undoes the outward cut, then undoes the list. -/
theorem formula (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (L : ℝ)
    (ha : v.active = Cut.finalSet m.flow Ω L)
    (hb : v.back = walk dom p P ∘ m.flow.Φ (-L)) (u : Scalar Ω) :
    ⇑(v.operator dom.isOpen u) =ᵐ[volume.restrict Ω]
      (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
        (fun x => u (walk dom p P (m.flow.Φ (-L) x))) := by
  have h := v.act_ae dom.isOpen u
  unfold Cut.Passage.apply at h
  rw [ha,hb] at h
  rw [Cut.image]
  exact h

variable [CompactSpace K] [T2Space K]

/-- Fixed finite lists, including signed available probes, for any
viscosity and any compactly indexed family of controls and data.
The same coefficient works for all parameters and force representatives. -/
theorem fixed (hY : ProfileLift p Y) (hcut : Cut.realizes m dom)
    (hL : 0 < L) (he : eligible P)
    (hs : path_clear dom p (Cut.initial m.flow (closure Ω) L) P)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ Ioo a T ∧
      (∫ t in a..T, β t) = -L ∧
      (∀ t ∈ Icc a T, (∫ s in a..t, β s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K,Scalar Ω),
        Response dom p I.φ ν T X F B V ∧
        Response dom p I.φ ν T X F (fun k => B k + β) Z ∧
        ∀ k, (⇑(W k) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V k (walk dom p P (m.flow.Φ (-L) x)))) ∧ ‖Z k - W k‖ < ε := by
  obtain ⟨v,hv,hw,h⟩ := passage hY hcut hL he hs
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := Short.viscosity h hY I.trace I.nonzero hν ha ht hη hε X F hB
  let W : C(K,Scalar Ω) := ⟨fun k => v.operator dom.isOpen (V k),
    (v.operator dom.isOpen).continuous.comp V.continuous⟩
  exact ⟨β,hβ.piece.smooth,hβ.piece.compact,hβ.piece.support,(totals hβ ha).1,
    (totals hβ ha).2,V,Z,W,hV,hZ,fun k => ⟨formula dom m L hv hw _,hc k⟩⟩

end SingleControl.ClearanceBridge
