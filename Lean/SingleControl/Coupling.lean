module
public import SingleControl.Refine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coarse transition matrix of a coupling with equal marginals -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Equiv

variable {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {a b : X → Option I} {v : ℝ}

structure EqualCells (μ : Measure X) (v : ℝ) (a : X → Option I) : Prop where
  meas : ∀ i, MeasurableSet {x | a x = some i}
  area : ∀ i, μ.real {x | a x = some i} = v

theorem EqualCells.comp (h : EqualCells μ v a) {f : Y → X} (hf : MeasurePreserving f ν μ) :
    EqualCells ν v (a ∘ f) := by
  refine ⟨fun i => (h.meas i).preimage hf.measurable, fun i => ?_⟩
  exact (congrArg ENNReal.toReal (hf.measure_preimage (h.meas i).nullMeasurableSet)).trans
    (h.area i)

def mass (μ : Measure X) (a b : X → Option I) (i j : I) : ℝ :=
  μ.real (transition a b i j)

def weights (μ : Measure X) (v : ℝ) (a b : X → Option I) (i j : I) : ℝ :=
  mass μ a b i j / v

def hole (a : X → Option I) := {x | a x = none}

variable [IsFiniteMeasure μ] [Fintype I]

theorem slice (ha : EqualCells μ v a) {D : Set X} (hd : MeasurableSet D) :
    (∑ j, μ.real {x | x ∈ D ∧ a x = some j}) = μ.real (D \ hole a) := by
  let C (i : I) := {x | x ∈ D ∧ a x = some i}
  have hm : ∀ i ∈ (Finset.univ : Finset I), MeasurableSet (C i) :=
    fun i _ => hd.inter (ha.meas i)
  have hdis : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint C := by
    intro a' _ b' _ hab
    exact disjoint_left.mpr (fun x hx hy => hab (Option.some.inj (hx.2.symm.trans hy.2)))
  have he : (⋃ i ∈ (Finset.univ : Finset I), C i) = D \ hole a := by
    ext x
    cases hx : a x <;> simp [C,hole,hx]
  rw [← he,measureReal_biUnion_finset hdis hm]

omit [IsFiniteMeasure μ] in
theorem EqualCells.hole_meas (ha : EqualCells μ v a) : MeasurableSet (hole a) := by
  have he : hole a = (⋃ i, {x | a x = some i})ᶜ := by
    ext x
    cases hx : a x <;> simp [hole,hx]
  exact he.symm ▸ (MeasurableSet.iUnion ha.meas).compl

theorem sum_row (ha : EqualCells μ v a) (hb : EqualCells μ v b) (i : I) :
    (∑ j, mass μ a b i j) = μ.real ({x | a x = some i} \ hole b) :=
  slice hb (ha.meas i)

theorem weights_sub (ha : EqualCells μ v a) (hb : EqualCells μ v b) (hv : 0 < v) :
    Substochastic (weights μ v a b) := by
  have aux {a b : X → Option I} (ha : EqualCells μ v a) (hb : EqualCells μ v b) (i) :
      (∑ j, weights μ v a b i j) ≤ 1 := by
    simp only [weights,← Finset.sum_div,sum_row ha hb,div_le_iff₀ hv,one_mul]
    exact (measureReal_mono sdiff_subset).trans_eq (ha.area i)
  refine ⟨fun _ _ => div_nonneg measureReal_nonneg hv.le,aux ha hb, fun j => ?_⟩
  convert aux hb ha j using 1
  exact Finset.sum_congr rfl (fun i _ => by simp [weights,mass,transition,and_comm])

theorem missing_le (ha : EqualCells μ v a) (hb : EqualCells μ v b) (hv : 0 < v) :
    v * missing (weights μ v a b) ≤ μ.real (hole b) := by
  rw [missing,Finset.mul_sum]
  let D := hole b
  calc
    _ = ∑ i, μ.real {x | x ∈ D ∧ a x = some i} := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [rowDef,weights,← Finset.sum_div,sum_row ha hb,mul_sub,mul_one,
        mul_div_cancel₀ _ hv.ne']
      have hs := measureReal_sdiff_add_inter (μ := μ) (s := {x | a x = some i}) hb.hole_meas
      rw [ha.area i,inter_comm] at hs
      exact sub_eq_of_eq_add' hs.symm
    _ = μ.real (D \ hole a) := slice ha hb.hole_meas
    _ ≤ _ := measureReal_mono sdiff_subset

end SingleControl.Grid
