module

public import SingleControl.Theorems.CountingChart

/-! # Placing finitely many torus points in one flat chart -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set FlowAnalysis Planar.TorusCriterion Planar.Interior.Shifts
open LocalTorusForcing (toTorus toTorus_surjective toTorus_continuous)
open TorusSobolev (Sobolev)
open TorusFourier (Torus)
open TorusStress (Convections admissible)
open RealSmoothSobolev (SmoothField realize)
open PhysicalMean (physicalMean)
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)

variable {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

/-- The chart need not be connected. Disjoint torus neighborhoods pick
one sheet of the covering near each of the finitely many points. -/
theorem finite_chart {ι : Type*} [Fintype ι] (t : ι → Torus) (ht : Function.Injective t) :
    ∃ (O : Set P) (p : ι → P), Flat O ∧ Function.Injective p ∧
      (∀ i, p i ∈ O) ∧ ∀ i, toTorus (p i) = t i := by
  choose p hp using fun i => toTorus_surjective (t i)
  obtain ⟨U,hU,hdis⟩ := (Set.finite_range t).t2_separation
  let D (i : ι) := disk (p i) (1/4) ∩ toTorus ⁻¹' U (t i)
  have hf (i : ι) : Flat (disk (p i) (1/4)) :=
    TorusStress.flat _ (by norm_num) (by norm_num)
  refine ⟨⋃ i, D i,p,⟨isOpen_iUnion (fun i =>
    (hf i).isOpen.inter ((hU _).2.preimage toTorus_continuous)),?_⟩,?_,?_,hp⟩
  · intro x hx y hy hxy
    obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj,hy'⟩ := Set.mem_iUnion.mp hy
    have he : i = j := by
      apply ht
      by_contra hn
      have h := hdis (Set.mem_range_self i) (Set.mem_range_self j) hn
      exact Set.disjoint_left.mp h hx' (by rw [hxy]; exact hy')
    subst j
    exact (hf i).inj hi hj hxy
  · intro i j hij
    apply ht
    rw [← hp,← hp,hij]
  intro i
  apply Set.mem_iUnion.mpr
  refine ⟨i,(mem_disk (by norm_num : (0:ℝ) < 1/4)).mpr (by simp),?_⟩
  exact Set.mem_preimage.mpr (by rw [hp]; exact (hU _).1)

/-- The exceptional centers on the quotient torus. The definition
quantifies over all lifts so it cannot depend on a chosen fundamental cell. -/
def exceptionalTorus (E : Submodule ℝ (Sobolev (m:ℝ))) : Set Torus :=
  {t | ¬∃ p r, toTorus p = t ∧ 0 < r ∧ 2*r < 1 ∧ Convections E (disk p r)}

theorem exceptional_lift {O : Set P} {p : P} (h : toTorus p ∈ exceptionalTorus E)
    (hp : p ∈ O) : p ∈ exceptional O (Convections E) := by
  refine ⟨hp,?_⟩
  rintro ⟨r,hr,hs,_,hl⟩
  exact h ⟨p,r,rfl,hr,hs,hl⟩

/-- The bound counts points of the torus itself, with the rank of its
global L² quotient. A point with several lifts is counted exactly once. -/
theorem torus_count {k : Energy.Forcing} (hm : m ≤ 1)
    (hc : IsClosed (E : Set (Sobolev (m:ℝ)))) (hs : Energy.Torus.Stable m k E)
    (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    [Module.Finite ℝ (periodicL2 ⧸ periodicVorticities hm E)] :
    (exceptionalTorus E).Finite ∧ (exceptionalTorus E).ncard ≤
      2 * Module.finrank ℝ (periodicL2 ⧸ periodicVorticities hm E) := by
  apply count
  intro ι inst ht t hi hb
  obtain ⟨O,p,ho,hp,hpo,he⟩ := finite_chart t hi
  obtain ⟨hfin,hr⟩ := chart_rank (E := E) ho hm
  obtain ⟨hf,hq⟩ := chart_count ho hm hc hs hz
  have hsub : Set.range p ⊆ exceptional O (Convections E) := by
    rintro _ ⟨i,rfl⟩
    exact exceptional_lift (by rw [he]; exact hb i) (hpo i)
  have h := (Set.ncard_le_ncard hsub hf).trans (hq.trans (Nat.mul_le_mul_left 2 hr))
  rw [Set.ncard_range_of_injective hp,Nat.card_eq_fintype_card,ht] at h
  exact (Nat.not_succ_le_self _) h

end SingleControl.Counting
