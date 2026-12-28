module
public import SingleControl.CoreInterior
public import SingleControl.CoreCells

/-! # Connectivity of the finite set of squares touching the interior subset -/
@[expose] public noncomputable section
namespace SingleControl.Lattice
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ K : Set Plane} {ε h : ℝ} {i j : Index} {x y : Plane}

variable {S : Finset Index}

def linked {S : Finset Index} (i j : ↥S) : Prop :=
  Relation.ReflTransGen (fun a b : ↥S => Adj a.val b.val) i j

/-- If two closed squares meet the same point of K then they can be
linked by at most two edge steps. For a corner intersection the
intermediate closed square contains that same point. -/
theorem corner (hh : 0 < h) (hs : ∀ i, i ∈ S ↔ i ∈ touching h K)
    (hx : x ∈ K) (a b : ↥S) (ha : x ∈ closedCell h a.val) (hb : x ∈ closedCell h b.val) :
    linked a b := by
  let k : Index := (a.val.1,b.val.2)
  have hk : k ∈ S := (hs k).mpr ⟨x,hx,ha.1,hb.2⟩
  let c : ↥S := ⟨k,hk⟩
  have hac : linked a c := by
    rcases neighbor_coord hh ha.2 hb.2 with h|h
    · have he : a = c := Subtype.ext (Prod.ext rfl h)
      rw [he]
      exact .refl
    · exact .single (Or.inl ⟨rfl,h⟩)
  rcases neighbor_coord hh ha.1 hb.1 with h|h
  · have he : c = b := Subtype.ext (Prod.ext h rfl)
    rwa [← he]
  · exact Relation.ReflTransGen.tail hac (Or.inr ⟨rfl,h⟩)

def patch (h : ℝ) {S : Finset Index} (P : ↥S → Prop) :=
  ⋃ i : ↥S, ⋃ _ : P i, closedCell h i.val

theorem patch_closed (h : ℝ) {S : Finset Index} (P : ↥S → Prop) :
    IsClosed (patch h P) := by
  unfold patch
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
    isClosed_Icc.prod isClosed_Icc

theorem touching_connected (hh : 0 < h) (hk : IsPreconnected K)
    (hs : ∀ i, i ∈ S ↔ i ∈ touching h K) (a b : ↥S) : linked a b := by
  classical
  by_contra hn
  let U := patch h (fun i => linked a i)
  let V := patch h (fun i => ¬ linked a i)
  have hU : IsClosed U := patch_closed h _
  have hV : IsClosed V := patch_closed h _
  have hc : K ⊆ U ∪ V := by
    intro x hx
    obtain ⟨i,hi⟩ := containing_cell hh x
    have hi' := in_closed hi
    let j : ↥S := ⟨i,(hs i).mpr ⟨x,hx,hi'⟩⟩
    by_cases he : linked a j
    · exact Or.inl (mem_iUnion₂.mpr ⟨j,he,hi'⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,he,hi'⟩)
  obtain ⟨x,hx,hx'⟩ := (hs _).mp a.property
  obtain ⟨y,hy,hy'⟩ := (hs _).mp b.property
  have hu : (K ∩ U).Nonempty := ⟨x,hx,mem_iUnion₂.mpr ⟨a,Relation.ReflTransGen.refl,hx'⟩⟩
  have hv : (K ∩ V).Nonempty := ⟨y,hy,mem_iUnion₂.mpr ⟨b,hn,hy'⟩⟩
  obtain ⟨z,hz,h₁,h₂⟩ := isPreconnected_closed_iff.mp hk U V hU hV hc hu hv
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h₁
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp h₂
  exact hj (Relation.ReflTransGen.trans hi (corner hh hs hz i j hi' hj'))

theorem touching_covers (hh : 0 < h) (hs : ∀ i, i ∈ S ↔ i ∈ touching h K) :
    K ⊆ ⋃ i ∈ S, cell h i := by
  intro x hx
  obtain ⟨i,hi⟩ := containing_cell hh x
  exact mem_iUnion₂.mpr ⟨i,(hs _).mpr ⟨x,hx,in_closed hi⟩,hi⟩

/-- Select a positive grid spacing below ε and a finite, edge-connected
system of squares. All their closures are inside the domain. -/
theorem core (dom : Domain Ω Γ) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < ε ∧ ∃ S : Finset Index,
      (∀ i ∈ S, closedCell h i ⊆ Ω) ∧
      (∀ i j : ↥S, Relation.ReflTransGen (fun a b : ↥S => Adj a.val b.val) i j) ∧
      (volume.restrict Ω).real (⋃ i ∈ S, cell h i)ᶜ < ε := by
  obtain ⟨K,hk,hp,hΩ,hμ⟩ := compact_core dom he
  obtain ⟨d,hd,hD⟩ := hk.exists_cthickening_subset_open dom.isOpen hΩ
  let h := min (ε/2) d
  have hh : 0 < h := lt_min (half_pos he) hd
  have hf := touching_finite hh hk
  let S := hf.toFinset
  have hs : ∀ i, i ∈ S ↔ i ∈ touching h K := fun _ => hf.mem_toFinset
  refine ⟨h,hh,(min_le_left _ _).trans_lt (half_lt_self he),S,?_,touching_connected hh hp hs,?_⟩
  · intro i hi x hx
    obtain ⟨y,hy,hy'⟩ := (hs i).mp hi
    exact hD (Metric.mem_cthickening_of_dist_le x y d K hy
      ((diameter_le hx hy').trans (min_le_right _ _)))
  · rw [measureReal_restrict_apply' dom.isOpen.measurableSet]
    exact ENNReal.toReal_lt_of_lt_ofReal ((measure_mono
      (show (⋃ i ∈ S, cell h i)ᶜ ∩ Ω ⊆ Ω \ K from fun x hx =>
        ⟨hx.2,fun hk => hx.1 (touching_covers hh hs hk)⟩)).trans_lt hμ)

end SingleControl.Lattice
