module
public import SingleControl.Subdivision
public import SingleControl.CoreConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The hypotheses on the spatial lattice hold in every admissible domain -/
@[expose] public noncomputable section
namespace SingleControl.Lattice
open MeasureTheory Set Filter Hamilton Grid Relation
open LocalizedBoundary LocalizedBoundary.Spatial

variable {h d : ℝ} {N : ℕ} {Ω Γ : Set Plane} {I : Type} {z : I → Index}

theorem cell_meas (h : ℝ) (i : Index) : MeasurableSet (cell h i) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem cell_area (hh : 0 < h) (i : Index) (hi : cell h i ⊆ Ω) :
    (volume.restrict Ω).real (cell h i) = h^2 := by
  rw [measureReal_def,Measure.restrict_apply (cell_meas h i),inter_eq_self_of_subset_left hi,
    ← measureReal_def,cell,Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Ico,Real.volume_real_Ico]
  simp only [mul_add,mul_one,add_sub_cancel_left,max_eq_left hh.le,sq]

theorem parent {a : Plane → Option I} {c : Plane → Option (I × Fin (N^2))}
    (hd : 0 < d) (hdh : d*N = h) (ha : ∀ x i, a x = some i ↔ x ∈ cell h (z i))
    (hc : ∀ x p, c x = some p ↔ x ∈ cell d (fine z (codes I N p))) :
    coarse c = a := by
  funext x
  cases hcx : c x with
  | some p =>
    have hm := (hc x p).mp hcx
    have he := (ha x p.1).mpr ((cell_iff hd hdh _ _).mpr ⟨digits N p.2,hm⟩)
    simp [coarse,hcx,he]
  | none =>
    cases hax : a x with
    | none => simp [coarse,hcx]
    | some i =>
      obtain ⟨k,hk⟩ := (cell_iff hd hdh _ _).mp ((ha x i).mp hax)
      obtain ⟨l,rfl⟩ := (digits N).surjective k
      have absurdEq := hcx.symm.trans ((hc x (i,l)).mpr hk)
      cases absurdEq

theorem reindex {X Y : Type} (e : Y ≃ X) {R : X → X → Prop} {Q : Y → Y → Prop}
    (hc : ∀ i j, ReflTransGen R i j) (he : ∀ i j, R (e i) (e j) → Q i j) (i j : Y) :
    ReflTransGen Q i j := by
  have hf (x y : X) (h : ReflTransGen R x y) : ReflTransGen Q (e.symm x) (e.symm y) := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (he _ _ (by simpa using h))
  simpa using hf _ _ (hc (e i) (e j))

theorem refine_cells [DecidableEq I] (dom : Domain Ω Γ) (hh : 0 < h)
    (hi : ∀ i, cell h (z i) ⊆ Ω) (hz : Function.Injective z)
    (hs : ∀ i j, ReflTransGen (fun a b => Adj (z a) (z b)) i j)
    {a : Plane → Option I} (ha : ∀ x i, a x = some i ↔ x ∈ cell h (z i)) :
    Refinements (volume.restrict Ω) (motions Ω) (h^2) a := by
  apply refinements dom
  intro N hn
  let d := h/N
  have hd : 0 < d := by unfold d; positivity
  have hdh : d*N = h := div_mul_cancel₀ _ (by positivity)
  let q := (fine z) ∘ (codes I N)
  have hq : Function.Injective q := (fine_inj hz).comp (codes I N).injective
  have hm (p) : cell d (q p) ⊆ Ω := by
    intro x hx
    exact hi p.1 ((cell_iff hd hdh _ _).mpr ⟨digits N p.2,hx⟩)
  obtain ⟨c,hc⟩ := labels hd hq
  refine ⟨c,parent hd hdh ha hc,⟨?_,?_⟩,?_⟩
  · intro p
    have he : {x | c x = some p} = cell d (q p) := Set.ext fun x => hc x p
    rw [he]
    exact cell_meas _ _
  · intro p
    have he : {x | c x = some p} = cell d (q p) := Set.ext fun x => hc x p
    rw [he,cell_area hd _ (hm p)]
    simp [d,div_pow]
  · apply reindex (codes I N) (joins hn hs)
    exact fun _ _ h => neighbour hc hm hd h

theorem tiling (dom : Domain Ω Γ) (ε : ℝ) (he : 0 < ε) :
    Nonempty (Tiling (volume.restrict Ω) (motions Ω) ε) := by
  obtain ⟨h,hh,he',S,hS,hc,h₀⟩ := core dom he
  let z : ↥S → Index := Subtype.val
  have hz : Function.Injective z := Subtype.val_injective
  have hi (i : ↥S) : cell h (z i) ⊆ Ω := in_closed.trans (hS i i.property)
  obtain ⟨a,ha⟩ := labels hh hz
  let center (i : ↥S) : Plane := (h * (z i).1, h * (z i).2)
  have hm (i) : center i ∈ closedCell h (z i) := by
    simp [center,closedCell,mul_add,hh.le]
  have hf (i) : {x | a x = some i} = cell h (z i) := Set.ext fun x => ha x i
  refine ⟨{ I := ↥S, label := a, center := center, v := h^2, positive := by positivity
            equal := ⟨fun i => by rw [hf]; exact cell_meas _ _,
              fun i => by rw [hf]; exact cell_area hh _ (hi i)⟩
            small := fun x i hx =>
              (diameter_le (in_closed ((ha x i).mp hx)) (hm i)).trans_lt he'
            outside := ?_
            moves := refine_cells dom hh hi hz hc ha }⟩
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  apply le_trans _ h₀.le
  refine measureReal_mono ?_
  intro x hx hy
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hy
  have hhx : a x = none := hx
  rw [(ha x ⟨i,hi⟩).mpr hx'] at hhx
  cases hhx

end SingleControl.Lattice
