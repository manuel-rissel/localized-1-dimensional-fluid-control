module
public import SingleControl.ClearanceBridgeVaryExecution
public import SingleControl.ClearanceBridgeVaryList

/-! # Continuity of pullback for a moving list followed by the same cut -/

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

def Stable (dom : Domain Ω Γ) {A : Type} [TopologicalSpace A] (v : A → Cut.Passage Ω) :=
  ∀ {K : Type} [TopologicalSpace K] [CompactSpace K], ∀ u : C(K,A), ∀ X : C(K,Scalar Ω),
    Continuous (fun k => (v (u k)).operator dom.isOpen (X k))

theorem stable (dom : Domain Ω Γ) {D : Set Plane} (hc : IsCompact D)
    {W : A → Plane → Plane} (hw : ContinuousOn (advance W) (univ ×ˢ D))
    (ha : ∀ i, (v i).active = l.active) (hb : ∀ i, (v i).back = W i ∘ l.back)
    (hm : MapsTo l.back l.active D) : Stable dom v := by
  intro K _ _ u X
  apply continuous_iff_continuousAt.mpr
  intro k
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := passage_estimate dom (isCompact_range X.continuous) (half_pos he)
  let D' := ↥D
  let f (q : A × D') := W q.1 q.2
  have hf : Continuous f := (continuous_snd.comp_continuousOn hw).comp_continuous
    (continuous_fst.prodMk continuous_snd.subtype_val) (fun q => ⟨mem_univ _,q.2.property⟩)
  have hv : Continuous (fun q : A × D' => dist (f q) (f (u k,q.2))) :=
    hf.dist (hf.comp (continuous_const.prodMk continuous_snd))
  let : CompactSpace D' := isCompact_iff_compactSpace.mp hc
  have h₀ : ({u k} : Set A) ×ˢ (univ : Set D') ⊆ {q | dist (f q) (f (u k,q.2)) < δ} := by
    rintro ⟨_,x⟩ ⟨rfl,_⟩
    simpa using hδ
  obtain ⟨U,V,hU,_,hu,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_lt hv continuous_const) h₀
  filter_upwards [u.continuous.continuousAt (hU.mem_nhds (hu (mem_singleton _))),
    Metric.tendsto_nhds.mp (X.continuous.tendsto k) _ (half_pos he)] with j hj hx
  have hv' : ∀ x ∈ (v (u j)).active, dist ((v (u j)).back x) ((v (u k)).back x) ≤ δ := by
    intro x h
    rw [ha] at h
    rw [hb,hb]
    exact (@hUV (u j,⟨l.back x,hm h⟩) ⟨hj,hV (mem_univ _)⟩).le
  have hv'' := hh _ _ ((ha (u j)).trans (ha (u k)).symm) hv' _ (mem_range_self k)
  rw [dist_eq_norm] at hx ⊢
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((v (u j)).operator dom.isOpen (X k)) _).trans_lt
  rw [← map_sub]
  exact (add_lt_add (((v (u j)).norm_act dom.isOpen _).trans_lt hx) hv'').trans_eq
    (add_halves ε)

variable {P : List (A → Leg dom p Y I)}

theorem execute [CompactSpace A] [T2Space A] (hY : ProfileLift p Y)
    (m : Cut.OutwardLift p Y) (hL : 0 < L)
    (hf : ∀ g ∈ P, Family g)
    (hs : ∀ i, clear (Cut.initial m.flow (closure Ω) L) (atIndex P i)) :
    ∃ v : A → Cut.Passage Ω, (∀ i, (v i).active = Cut.finalSet m.flow Ω L) ∧
      (∀ i, EqOn (v i).back (run (atIndex P i) ∘ m.flow.Φ (-L)) (Cut.finalSet m.flow Ω L)) ∧
      Stable dom v ∧ Execute dom c Y I.φ v L := by
  let D := Cut.initial m.flow (closure Ω) L
  have hc := Cut.compact m.flow dom.bounded hL.le
  have hi := Cut.initial_sub m.flow (Ω := closure Ω) hL.le
  obtain ⟨W,hW,hcW,hw⟩ := family_list hY (isCompact_univ.prod hc)
    (fun _ _ hx => hi hx.2) hf (fun i => by simpa using hs i)
  let l := Cut.last m.flow dom.isOpen L hL.le
  have hm : MapsTo l.back l.active D := fun _ hx => (Cut.accepted m.flow hL.le hx).1
  have hm' (i : A) (x) (hx : x ∈ l.active) :
      (i,l.back x) ∈ univ ×ˢ D := ⟨mem_univ _,hm hx⟩
  let v := hW.passage (fun _ => l) hm'
  refine ⟨v,fun _ => rfl,fun i x hx => hw i _ (hm' i x hx),?_,?_⟩
  · exact stable (v := v) (l := l) dom hc hcW (fun _ => rfl) (fun _ => rfl) hm
  exact combine (hW.links (fun _ => l) v hm' (fun _ => rfl) (fun _ _ _ => rfl))
    (outflow I hY (realization dom hY m) hL)

end SingleControl.ClearanceBridge.Vary
