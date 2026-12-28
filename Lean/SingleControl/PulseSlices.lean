module

public import SingleControl.PulseCartesian
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Integration of derivatives on open slices

An open bounded slice of a fluid domain may have infinitely many components.
A primitive vanishing on the frontier gives zero on every component, hence
zero integral on the entire slice.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary.Spatial (Plane)

private theorem open_interval {C : Set ℝ} (ho : IsOpen C) (hc : IsPreconnected C)
    (hn : C.Nonempty) (hl : BddBelow C) (hu : BddAbove C) :
    C = Ioo (sInf C) (sSup C) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,b,h,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨u,hau,hux⟩ := exists_between h.1
    obtain ⟨v,hxv,hvb⟩ := exists_between h.2
    exact ⟨lt_of_le_of_lt (csInf_le hl (h' ⟨hau,hux.trans h.2⟩)) hux,
      lt_of_lt_of_le hxv (le_csSup hu (h' ⟨h.1.trans hxv,hvb⟩))⟩
  · intro hx
    obtain ⟨u,hu,hux⟩ := exists_lt_of_csInf_lt hn hx.1
    obtain ⟨v,hv,hxv⟩ := exists_lt_of_lt_csSup hn hx.2
    exact hc.ordConnected.out hu hv ⟨hux.le,hxv.le⟩

private theorem component_frontier {S : Set ℝ} (ho : IsOpen S) (x : ℝ) :
    frontier (connectedComponentIn S x) ⊆ frontier S := by
  intro z hz
  refine ⟨closure_mono (connectedComponentIn_subset S x) hz.1, ?_⟩
  intro hin
  have hn := mem_connectedComponentIn (interior_subset hin)
  obtain ⟨t,ht,hx⟩ := mem_closure_iff.mp hz.1 _ ho.connectedComponentIn hn
  have he := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq ht).symm
  apply hz.2
  rw [ho.connectedComponentIn.interior_eq, he]
  exact hn

theorem integrate_open_slice {S : Set ℝ} (ho : IsOpen S)
    (hl : BddBelow S) (hu : BddAbove S) {F G : ℝ → ℝ}
    (hg : Continuous G) (hd : ∀ x, HasDerivAt F (G x) x)
    (hz : ∀ x ∈ frontier S, F x = 0) :
    ∫ x in S, G x = 0 := by
  let components := (connectedComponentIn S) '' S
  let C : components → Set ℝ := Subtype.val
  have hpair : Pairwise (Function.onFun Disjoint C) := by
    intro i j hne
    refine Set.disjoint_left.mpr ?_
    intro x hxi hxj
    apply hne
    apply Subtype.ext
    obtain ⟨u,_,hu⟩ := i.property
    obtain ⟨v,_,hv⟩ := j.property
    change x ∈ i.val at hxi
    change x ∈ j.val at hxj
    rw [← hu] at hxi
    rw [← hv] at hxj
    rw [← hu, ← hv, connectedComponentIn_eq hxi, connectedComponentIn_eq hxj]
  have hopen (i) : IsOpen (C i) := by
    obtain ⟨u,_,hu⟩ := i.property
    change IsOpen i.val
    exact hu ▸ (ho.connectedComponentIn (x := u))
  have hne (i) : (C i).Nonempty := by
    obtain ⟨u,h,hu⟩ := i.property
    change i.val.Nonempty
    exact ⟨u,hu ▸ mem_connectedComponentIn h⟩
  have : Countable components := hpair.countable_of_isOpen_disjoint hopen hne
  have hcov : (⋃ i, C i) = S := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨z,_,hz⟩ := i.property
      change x ∈ i.val at hi
      rw [← hz] at hi
      exact connectedComponentIn_subset S z hi
    · intro hx
      exact ⟨⟨_,x,hx,rfl⟩,mem_connectedComponentIn hx⟩
  have hgi : IntegrableOn G (⋃ i, C i) := by
    rw [hcov]
    exact (hg.integrableOn_Icc (a := sInf S) (b := sSup S)).mono_set
      (fun _ hx => ⟨csInf_le hl hx,le_csSup hu hx⟩)
  rw [← hcov,integral_iUnion (fun i => (hopen i).measurableSet) hpair hgi]
  refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans tsum_zero
  intro i
  obtain ⟨x,_,he⟩ : ∃ x ∈ S, connectedComponentIn S x = C i := i.property
  have hc : IsPreconnected (C i) := he ▸ isPreconnected_connectedComponentIn
  have hs : C i ⊆ S := he ▸ connectedComponentIn_subset S x
  have hfr : frontier (C i) ⊆ frontier S := he ▸ component_frontier ho x
  let a := sInf (C i)
  let b := sSup (C i)
  have heq : C i = Ioo a b := open_interval (hopen i) hc (hne i) (hl.mono hs) (hu.mono hs)
  have hab : a < b := nonempty_Ioo.mp (heq ▸ hne i)
  have hfr' : Icc a b \ Ioo a b ⊆ frontier S := by
    rw [heq,frontier,closure_Ioo hab.ne,isOpen_Ioo.interior_eq] at hfr
    exact hfr
  have hfa := hz a (hfr' ⟨left_mem_Icc.mpr hab.le,fun h => (lt_irrefl _) h.1⟩)
  have hfb := hz b (hfr' ⟨right_mem_Icc.mpr hab.le,fun h => (lt_irrefl _) h.2⟩)
  rw [heq,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hg.intervalIntegrable _ _),hfa,hfb,sub_self]

end SingleControl.Pulse.Cartesian
