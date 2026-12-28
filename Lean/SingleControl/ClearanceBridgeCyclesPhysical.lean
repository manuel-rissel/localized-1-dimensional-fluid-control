module
public import SingleControl.ClearanceBridgeCyclesCut

/-! # Physical endpoint estimate and explicit reversal decomposition -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Playback
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

variable {Q : Scalar Ω →L[ℝ] Scalar Ω} [CompactSpace K] [T2Space K]
  {B : K → ℝ → ℝ} {J : Set ℝ}

open SingleControl.Reflection.Scaling

theorem Execute.finish (h : Execute dom c Y φ Q L)
    (hb : 0 < b) (ht : b ≤ T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) :
    ∃ γ > 0, ∃ δ > 0, ∀ a ∈ Ioo (max 0 (b-δ)) b,
      ∀ W : C(K,Scalar Ω), (∀ k, ‖W k-X k‖ < γ) →
    ∃ β, Execution a b L η β ∧ ∃ Z : C(K,Scalar Ω), ∀ k,
      Acts dom c Y φ a b (F k) β (recover dom (W k)) (Z k) ∧ ‖Z k-Q (X k)‖ < ε := by
  obtain ⟨ρ,hρ,δ,hδ,hu⟩ := Mesh.end_tolerance dom hb ht he
    (⟨fun k => Q (X k),Q.continuous.comp X.continuous⟩ : C(K,Scalar Ω)) F
  obtain ⟨γ,hγ,hγ'⟩ := Metric.uniformContinuous_iff.mp Q.uniformContinuous (ρ/2) (half_pos hρ)
  refine ⟨γ,hγ,δ,hδ,?_⟩
  rintro a ⟨ha',hab⟩ W hW
  obtain ⟨ha,hδ'⟩ := max_lt_iff.mp ha'
  obtain ⟨r,hr,β,hβ,V,hV⟩ := h ha (sub_pos.mpr hab)
    (show a+(b-a) ≤ T by linarith) hη (half_pos hρ) W F
  have hj : a+r < b := by linarith [hr.2]
  have hr' : a ≤ a+r := by linarith [hr.1]
  obtain ⟨Z,hZ⟩ := Mesh.coast dom (ha.le.trans hr') hj ht V F
  refine ⟨β,hβ.coast ha.le hr' hj.le,Z,?_⟩
  intro k
  have hc := free_acts dom c Y φ (F := F k) (a := a+r) (sub_pos.mpr hj) (hZ k)
  rw [add_sub_cancel] at hc
  refine ⟨by simpa using Acts.join hβ.piece (Mesh.empty_piece (a+r) b) hr' hj.le (hV k).1 hc,?_⟩
  have hq := hγ' (show dist (W k) (X k) < γ by rw [dist_eq_norm]; exact hW k)
  rw [dist_eq_norm] at hq
  have hv : ‖V k-Q (X k)‖ < ρ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Q (W k)) _).trans_lt
      ((add_lt_add (hV k).2 hq).trans_eq (add_halves _))
  apply hu (b-(a+r)) ⟨sub_pos.mpr hj,by linarith⟩ k _ hv
  rw [sub_sub_cancel]
  exact hZ k

theorem Execute.compare (h : Execute dom c Y φ Q L) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, Execution a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ 1 T X F B V ∧
      Response dom p φ 1 T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Q (V k)‖ < ε := by
  obtain ⟨b,hab,hb⟩ := exists_between ht
  obtain ⟨W,hW⟩ := hB.initial (dom := dom) hY hφ ha hab hb X F
  have hb' := ha.trans_lt hab
  have hT := hb'.trans hb
  obtain ⟨V,hV,hv⟩ := free_parameters (c := c) (Y := Y) (φ := φ) dom hb' hb W F
  obtain ⟨γ,hγ,δ,hδ,hu⟩ := h.finish hT le_rfl hη he V F
  obtain ⟨t,ht',U,hU⟩ := hv γ hγ δ hδ
  obtain ⟨hbt,hd⟩ := max_lt_iff.mp ht'.1
  have hm := max_lt (hb'.trans hbt) hd
  obtain ⟨β,hβ,Z,hZ⟩ := hu t ⟨hm,ht'.2⟩ U (fun k => (hU k).2)
  have hβ' := hβ.earlier (hab.trans hbt).le
  refine ⟨β,hβ',V,Z,hB.exists_response hY hφ hne hT ?_,
    hB.add_response hY hφ hne ha ht hβ'.toWindow ?_,fun k => (hZ k).2⟩
  · intro k
    exact add_acts hb'.le hb.le (hW k) (hB.zero hab k) (hV k)
  intro k
  have hp := add_acts hb'.le hbt.le (hW k) (hB.zero hab k) (hU k).1
  exact append_acts (hb'.trans hbt).le ht'.2.le hp (hB.zero (hab.trans hbt) k) hβ.toWindow (hZ k).1

theorem Execute.viscosity (h : Execute dom c Y φ Q L) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, Execution a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Q (V k)‖ < ε := by
  have hT := ha.trans_lt ht
  obtain ⟨R,hR⟩ := reduced_drive Ω hν hT
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := h.compare hY hφ hne (mul_nonneg hν.le ha)
    (mul_lt_mul_of_pos_left ht hν) hη (div_pos he hν) (ν⁻¹ • X) (R.comp F) (hB.rescale hν)
  refine ⟨amplitude ν β,hβ.scale hν,ν • V,ν • Z,?_,?_,?_⟩
  · simpa only [undo hν] using hV.scale hν hT X F hR
  · simpa only [amplitude_add,undo hν] using hZ.scale hν hT X F hR
  intro k
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,map_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg hν.le]
  exact (lt_div_iff₀' hν).mp (hc k)

variable {P : List (Leg dom p Y I)}

/-- Cleared physical transport with a finite decomposition of the actual
control into oppositely balanced reversal pairs and one terminal cut. -/
theorem cleared_cycles (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hL : 0 < L) (hs : clear (Cut.initial m.flow (closure Ω) L) P)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : Prior T a B) :
    ∃ β, Execution a T L η β ∧ ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ Ioo a T ∧
      (∫ t in a..T, β t) = -L ∧
      (∀ t ∈ Icc a T, (∫ s in a..t, β s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K,Scalar Ω),
        Response dom p I.φ ν T X F B V ∧
        Response dom p I.φ ν T X F (fun k => B k + β) Z ∧
        ∀ k, (⇑(W k) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V k (run P (m.flow.Φ (-L) x)))) ∧ ‖Z k - W k‖ < ε := by
  obtain ⟨v,hv,hw,h⟩ := execute hY m hL hs
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := Execute.viscosity h hY I.trace I.nonzero hν ha ht hη hε X F hB
  let W : C(K,Scalar Ω) := ⟨fun k => v.operator dom.isOpen (V k),
    (v.operator dom.isOpen).continuous.comp V.continuous⟩
  exact ⟨β,hβ,hβ.piece.smooth,hβ.piece.compact,hβ.piece.support,(totals hβ.toWindow ha).1,
    (totals hβ.toWindow ha).2,V,Z,W,hV,hZ,fun k => ⟨pull_formula m L P hv hw _,hc k⟩⟩

end SingleControl.ClearanceBridge.Playback
