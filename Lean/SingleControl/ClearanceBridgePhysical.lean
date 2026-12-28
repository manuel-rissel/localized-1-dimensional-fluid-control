module
public import SingleControl.ClearanceBridgeWindow

/-! # Physical realization of the terminal cut -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

/-- Outflow uses the original coupled normal and vorticity coefficients.
Comparison with the negative pulse keeps its upper primitive bound. -/
theorem outflow (I : Law p) (hY : ProfileLift p Y) (h : Cut.realizes m dom) (hL : 0 < L) :
    Short dom c Y I.φ ((Cut.last m.flow dom.isOpen L hL.le).operator dom.isOpen) L := by
  have hC : ConeRealization dom p Y I.φ := by
    intro T η ε
    exact Cone.Passive.realization dom hY I.trace I.nonzero
  intro a d T η ε ha hd ht hη he K _ _ _ X F
  have he' : 0 < ε/3 := by positivity
  obtain ⟨r,hr,hfree⟩ := short_free dom ha.le hd ht he' X F
  obtain ⟨f,hf⟩ := joint_drive ha.le hr.1.le (by linarith [hr.2] : a+r ≤ T) F
  let R := (recover dom).comp X
  let p : K → Data Ω r := fun k => (R k,f k)
  have hp : Continuous p := R.continuous.prodMk f.continuous
  obtain ⟨s,hs,hsr,hs'⟩ := (h.finish hY zero_lt_one hL hr.1 (isCompact_range hp) he' hr.1).exists
  obtain ⟨δ,hδ,hδ',hα,hcut⟩ := hs'.exists
  obtain ⟨B,⟨J,hB⟩,hz,hp',hb⟩ :=
    hC.negative I.trace hr.1 hη he' R f hα (Cut.signal_nonpos hL.le hδ _)
  have hβ := negative (hB.valid ()) hL hδ hδ'.le (sub_le_self r hs.le) (hz ()) (hp' ())
  obtain ⟨G,hG,Z,hZ⟩ := actual_response dom hY I.trace hr.1 hB R f F hf
  refine ⟨r,⟨hr.1.le,hr.2⟩,_,shift hβ ha.le hr.1,
    ⟨fun k => Z (k,()),Z.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun k => ⟨(hZ k ()).2,?_⟩⟩
  obtain ⟨q,z,hq,hz',he₁⟩ := cut_reads hL hr.1 hcut (p k) (mem_range_self k)
  have he₂ := hb k () _ (hG ()) _ _ (hZ k ()).1 hz'
  let V := Cut.last m.flow dom.isOpen L hL.le
  let S := V.operator dom.isOpen
  have he₃ : ‖S q - S (X k)‖ < ε/3 := by
    rw [← map_sub]
    exact (V.norm_act dom.isOpen _).trans_lt (hfree k q (gap_force hq (hf k)))
  have he₄ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add he₂ he₁)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add he₄ he₃).trans_eq (by linarith))

theorem passage (hY : ProfileLift p Y) (hcut : Cut.realizes m dom) (hL : 0 < L)
    {P : List (Probe I × ℝ)} (he : eligible P)
    (hs : path_clear dom p (Cut.initial m.flow (closure Ω) L) P) :
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω L ∧
      v.back = walk dom p P ∘ m.flow.Φ (-L) ∧ Short dom c Y I.φ (v.operator dom.isOpen) L := by
  have h := (walk_forward hY (Cut.compact m.flow dom.bounded hL.le)
    (Cut.initial_sub m.flow (Ω := closure Ω) hL.le) he hs).1
  let l := Cut.last m.flow dom.isOpen L hL.le
  have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) L) :=
    fun _ hx => (Cut.accepted m.flow hL.le hx).1
  refine ⟨h.passage l hm,rfl,rfl,?_⟩
  intro a d T η ε
  exact extend (h.links l (h.passage l hm) hm rfl (fun _ _ => rfl)) (outflow I hY hcut hL)

end SingleControl.ClearanceBridge
