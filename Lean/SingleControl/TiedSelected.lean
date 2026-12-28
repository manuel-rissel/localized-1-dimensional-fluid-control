module
public import SingleControl.TiedArc
public import SingleControl.SignedRealization
public import SingleControl.JointExtension

/-! # Selection of a nonsingleton class and its physical arclength copies -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

open SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reversal
open SingleControl.SignedRealization (Law)
variable {I : Law p} {Z : H Ω} {ι : Type} [Fintype ι]

open SingleControl.Inlet
open SingleControl.SignedRealization (tied mem_tied copies Stable copySign)
variable {t v : ℝ} {B : Band p t} {i : Fibre p t}
  {L : Finset (SignedRealization.Probe I)}

/-- The selected tie class, its fixed packet window, and an open interval
in the arclength of the first branch. -/
structure ClassWindow (dom : Domain Ω Γ) (Z : H Ω) (B : Band p t) (i : Fibre p t)
    {I : Law p} (L : Finset (SignedRealization.Probe I)) (v : ℝ) where
  l : ℝ
  r : ℝ
  x : ℝ
  y : ℝ
  small : x < y
  sub : Ioo x y ⊆ B.a i '' Ioo l r
  stable : Stable dom B L i v l r
  response : ∀ j ∈ tied dom B L i v, ∃ e d : ℝ,
    B.SignedCopies i j I.φ (Separate.Y dom p) (SignedRealization.V dom p (I := I)) l r e d
  packet : ∀ ψ g : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ B.a i '' Ioo l r →
    Reflection.Copied B i I.φ (Separate.Y dom p) (SignedRealization.V dom p) L l r ψ g →
    JointWall.Available dom c Z I.φ g

theorem self_mem (dom : Domain Ω Γ) (B : Band p t) (L : Finset (SignedRealization.Probe I))
    (i : Fibre p t) (v : ℝ) : i ∈ tied dom B L i v := mem_tied.mpr ⟨rfl,rfl,fun _ _ => rfl⟩

theorem choose_group (dom : Domain Ω Γ) (hz : ProfileLift p Z) (I : Law p)
    (ho : Overlap p I.φ) (hn : ¬ Reflection.LocalSaturation dom p I.φ) :
    ∃ (t : ℝ) (B : Band p t) (i : Fibre p t) (L : Finset (SignedRealization.Probe I)) (v : ℝ),
      Nontrivial ↥(tied dom B L i v) ∧ Nonempty (ClassWindow dom Z B i L v) := by
  obtain ⟨t,B,i,L,l,r,hs⟩ := select_signed I.trace ho
    (Y := Separate.Y dom p) (V := SignedRealization.V dom p (I := I))
    (tangentialY_continuous c (normalStream dom p).smooth).continuousOn
    (fun k => (SignedRealization.V_continuous dom p k).continuousOn)
  obtain ⟨v,hv⟩ := nonempty_Ioo.mpr hs.nonempty
  obtain ⟨a,b,ha,hb,hg⟩ := SignedRealization.single dom hz hs v hv
  have hi := hb.trans hs.inside
  have hw : Stable dom B L i v a b :=
    ⟨hi,ha,fun j u hu => ⟨fun h => (hs.complete i j v hv h).1 _ (hb hu) L,
      fun h => (hs.complete i j u (hb hu) h).1 _ hv L⟩⟩
  obtain ⟨x,y,hxy,hsub⟩ := B.contains_interval i (ha.1.trans ha.2) hi
  have hn' : ¬ B.Alone i I.φ (Separate.Y dom p) (SignedRealization.V dom p) L l r := by
    intro h
    have ho' := branch_open B hi i
    have hmem (s) (hh : s ∈ B.a i '' Ioo a b) : s ∈ Ioo 0 c.L ∧ deriv p.u s ≠ 0 := by
      obtain ⟨u,hu,rfl⟩ := hh
      exact ⟨positive_preimage p (B.positive.trans (hi hu).1) (B.right u (hi hu) i),
        B.slope_ne i (hi hu)⟩
    apply hn
    refine Reflection.RegularTraces.saturation ?_ hz I.trace
    exact Reflection.regular_of_open ho' ⟨_,mem_image_of_mem _ ha⟩
      (fun _ hs => (hmem _ hs).1) (fun _ hs => (hmem _ hs).2)
      (fun q hq hc hp => hg q q hq hc hp (Reflection.copied_singleton hs.inside h hb hp))
  obtain ⟨j,hij,hj,_⟩ := hs.or_copies.resolve_left hn'
  refine ⟨t,B,i,L,v,⟨⟨i,self_mem dom B L i v⟩,⟨j,mem_tied.mpr (hj _ hv L)⟩,
    fun he => hij (congrArg Subtype.val he)⟩,⟨⟨a,b,x,y,hxy,hsub,hw,?_,hg⟩⟩⟩
  intro k hk
  obtain ⟨e,d,he⟩ := (hs.complete i k v hv (mem_tied.mp hk)).2
  exact ⟨e,d,he.orientation,fun _ hu => he.sign _ (hb hu),fun _ hu => he.offset _ (hb hu),
    fun _ hu => he.slope _ (hb hu),fun _ hu => he.trace _ (hb hu),
    fun _ hu => he.tangential _ (hb hu),fun _ hu => he.probes _ (hb hu)⟩

end SingleControl.Tied
