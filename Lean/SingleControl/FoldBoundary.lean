module
public import SingleControl.FoldBoundaryLevels
public import SingleControl.FoldEnds
public import SingleControl.FoldWall

/-! # Endpoint transport and exhaustion by the common component -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι} {Q : Placement F}
  {x : Plane} {C : ι → ℝ}
local notation "Ψ" => Switched.Stream.ψ (normalStream dom p)
local notation "J" => (Switched.Stream.ψ (normalStream dom p) ∘ Arcs.ξ c)

open SingleControl.Reflection
open Planar.InletProof (flux flux_in flux_out)

theorem same_inlet {s : ℝ} (hs : s ∈ Ioo 0 c.L)
    (he : onWall c (flux p) (c.ξ s) = onWall c (flux p) x) :
    ∃ t ∈ Ioo 0 c.L, c.ξ t = x ∧ p.u t = p.u s := by
  rw [onWall_value _ (.inl hs),flux_in p hs] at he
  have hn := neg_neg_of_pos (p.in_pos _ hs)
  have hx : x ∈ c.ξ '' Planar.ArcControl.region c := by
    by_contra h
    rw [onWall_off _ h] at he
    exact hn.ne he
  obtain ⟨t,ht,rfl⟩ := hx
  rw [onWall_value _ ht] at he
  rcases ht with hi|ho
  · rw [flux_in p hi,neg_inj] at he
    exact ⟨t,hi,rfl,he.symm⟩
  rw [flux_out p ho] at he
  exact False.elim ((hn.trans (p.out_pos t ho)).ne he)

theorem Room.transport (r : Room Q) (C : ι → ℝ)
    (hΨ : ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i)
    (hcover : Ω ⊆ ⋃ i, (Q.S i).act '' closure r.D)
    (hpair : ∀ x ∈ frontier r.D, ∀ i, (Q.S i).act x ∈ Ω →
      ∃ j, F.e j ≠ F.e i ∧ (Q.S j).act x = (Q.S i).act x)
    (s : ℝ) (hs : s ∈ Ioo 0 c.L) (hn : J s ∉ exceptions F C) :
    ∃ i : ι, ∀ j : ι, ∃ t ∈ Ioo 0 c.L, p.u t = p.u s ∧
      J t = F.e j * (F.e i * (J s - C i)) + C j := by
  have hw := Placement.arc_front dom hs
  obtain ⟨i,x,hx,he⟩ := mem_iUnion.mp (r.closed_cover hcover hw.1)
  have hx' : x ∈ frontier r.D := by
    refine ⟨hx,?_⟩
    intro h
    have h' := r.maps i (interior_subset h)
    rw [he] at h'
    exact hw.2 (dom.isOpen.interior_eq.symm ▸ h')
  have hi : Ψ ((Q.S i).act x) ∉ exceptions F C := by rw [he]; exact hn
  have h (j) := r.regular_side hΨ hpair hx' i hi j
  refine ⟨i,?_⟩
  intro j
  have hf := wall_flux Q C r.D r.openD r.maps hΨ x i j hx
    ((h i).2.and (h j).2) (h i).1 (h j).1
  rw [he] at hf
  obtain ⟨t,ht,ht',hu⟩ := same_inlet hs hf
  refine ⟨t,ht,hu,?_⟩
  rw [Function.comp_apply,Function.comp_apply,ht',← he,r.back hΨ i hx,r.stream_closed hΨ j x hx]

theorem boundary_injective (r : Room Q) (C : ι → ℝ)
    (hΨ : ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i)
    (hc : ∀ i s, s ∈ Ioo F.a F.b → J (F.e i*s+F.d i) = F.e i*J s+C i)
    (hcover : Ω ⊆ ⋃ i, (Q.S i).act '' closure r.D)
    (hpair : ∀ x ∈ frontier r.D, ∀ i, (Q.S i).act x ∈ Ω →
      ∃ j, F.e j ≠ F.e i ∧ (Q.S j).act x = (Q.S i).act x) : Function.Injective F.e :=
  ends_injective F hc (exceptions_finite F C) (r.transport C hΨ hcover hpair)

/-- Two opposite signs already exhaust all possible orientations. An
interior frontier would therefore send every image into the interior,
contradicting the outer boundary property of the common component. -/
theorem Room.exhaust (r : Room Q) (hi : Function.Injective F.e)
    (hpair : ∀ x ∈ frontier r.D, ∀ i, (Q.S i).act x ∈ Ω →
      ∃ j, F.e j ≠ F.e i ∧ (Q.S j).act x = (Q.S i).act x) : r.D = Ω := by
  have hsub : r.D ⊆ Ω := by
    intro y hy
    simpa only [Q.base_act] using r.maps F.base hy
  obtain ⟨A,hA,_⟩ := r.patch
  obtain ⟨z,hz,_⟩ := hA.cross
  have : SimplyConnectedSpace Ω := dom.simplyConnected
  have hp : IsPathConnected Ω := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  refine Subset.antisymm hsub
    (hp.isConnected.isPreconnected.subset_of_closure_inter_subset r.openD ⟨z,hsub hz,hz⟩ ?_)
  rintro y ⟨hy,ho⟩
  by_contra hn
  have hf : y ∈ frontier r.D := ⟨hy,fun h => hn (interior_subset h)⟩
  have hb : (Q.S F.base).act y ∈ Ω := by rw [Q.base_act]; exact ho
  obtain ⟨j,hj,hj'⟩ := hpair y hf F.base hb
  obtain ⟨k,hk⟩ := r.outer y hf
  have h : (Q.S k).act y ∈ Ω := by
    rw [F.e_base] at hj
    rcases F.orient k with h|h
    · rwa [hi (h.trans F.e_base.symm)]
    rw [hi (h.trans ((F.orient j).resolve_left hj).symm),hj']
    exact hb
  exact hk.2 (dom.isOpen.interior_eq.symm ▸ h)

theorem full [Nontrivial ι] (r : Room Q) (C : ι → ℝ)
    (hΨ : ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i)
    (hc : ∀ i s, s ∈ Ioo F.a F.b → J (F.e i*s+F.d i) = F.e i*J s+C i)
    (hcover : Ω ⊆ ⋃ i, (Q.S i).act '' closure r.D)
    (hpair : ∀ x ∈ frontier r.D, ∀ i, (Q.S i).act x ∈ Ω →
      ∃ j, F.e j ≠ F.e i ∧ (Q.S j).act x = (Q.S i).act x) : r.D = Ω :=
  r.exhaust (boundary_injective r C hΨ hc hcover hpair) hpair

end SingleControl.Fold
