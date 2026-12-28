module

public import SingleControl.PulseGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# From a planar passive solution to a physical slot

A regular tubular chart covers the wall. The maximum principle on the
whole compact fluid region gives the bound at twice the depth of the
inner collar. The Cartesian equation then gives all the slot assumptions.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

/-- Arclength is taken on one half-open period. The two boundary levels
of the open collar belong to the physical wall and to the core respectively. -/
def strip (L δ : ℝ) : Set Plane := Ico 0 L ×ˢ Ioo 0 δ

structure Tube {L : ℝ} (f : Frame L) (A E : Set Plane) (δ : ℝ) : Prop where
  compact : IsCompact A
  depth : 0 < δ
  small : δ ≤ 1
  regular : ∀ s, ∀ d ∈ Icc 0 (2*δ), 0 < f.J s d
  wall : frontier A = range f.point
  inner : ∀ s, ∀ d ∈ Ioc 0 (2*δ), f.chart s d ∈ interior A
  injective : InjOn f.map (strip L δ)
  core : IsCompact E
  core_wall : frontier E ⊆ range (fun s => f.chart s δ)
  part : interior A = f.map '' strip L δ ∪ E
  disjoint : Disjoint (f.map '' strip L δ) E

def BoundaryData {L : ℝ} (f : Frame L) (u : Flow) (a b : ℝ → ℝ) (e ρ : ℝ) :=
  ∀ t ∈ Icc (e-ρ^2) e, ∀ s, u t (f.point s) = a s / ρ * b (phase e ρ t)

variable {L δ B e ρ : ℝ} {f : Frame L} {A E : Set Plane} {a b : ℝ → ℝ}
  {Y : Plane → Plane} {u : Flow}

namespace Tube
variable (T : Tube f A E δ)
include T

lemma core_subset : E ⊆ A := by
  refine Subset.trans ?_ (interior_subset (s := A))
  rw [T.part]
  exact subset_union_right

lemma chart_mem (x : ℝ) {d : ℝ} (hd : d ∈ Icc 0 (2*δ)) : f.chart x d ∈ A := by
  rcases hd.1.eq_or_lt with he|hl
  · rw [← he,f.at_wall]
    have hh : f.point x ∈ frontier A := by rw [T.wall]; exact mem_range_self _
    rw [T.compact.isClosed.frontier_eq] at hh
    exact hh.1
  · exact interior_subset (T.inner x d ⟨hl,hd.2⟩)

lemma global (p : ClassicalFlow A Y b e ρ u) (w : BoundaryData f u a b e ρ)
    (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hab : ∀ s, ∀ t ∈ Icc (0:ℝ) 1, |a s * b t| ≤ B)
    {q : ℝ} (hq : q ∈ Icc (e-ρ^2) e) {y : Plane} (hy : y ∈ A) :
    |u q y| ≤ B/ρ := by
  refine p.bound T.compact (by positivity) ?_ hq hy
  intro t ht x hx
  rw [T.wall] at hx
  obtain ⟨s,rfl⟩ := hx
  have hh : phase e ρ t ∈ Icc (0:ℝ) 1 := by
    unfold phase
    constructor <;> field_simp <;> linarith [ht.1,ht.2]
  rw [w t ht s,div_mul_eq_mul_div,abs_div,abs_of_pos hρ]
  exact div_le_div_of_nonneg_right (hab _ _ hh) hρ.le

theorem slot (p : ClassicalFlow A Y b e ρ u) (w : BoundaryData f u a b e ρ)
    (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hab : ∀ s, ∀ t ∈ Icc (0:ℝ) 1, |a s * b t| ≤ B)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (h : ∀ s, ∀ d ∈ Icc 0 (2*δ), f.total Y s d ≤ B) :
    PassiveSlot (f.geometry hY h) (f.pull u) b a L e ρ where
  cont := p.cont.comp (continuous_fst.prodMk (f.cmap.comp continuous_snd)).continuousOn
    (fun x hx => ⟨hx.1,T.chart_mem _ hx.2.2⟩)
  periodic t _ d _ x := by simp only [Frame.pull,f.add_period]
  init s d hd := p.init _ (T.chart_mem _ hd)
  wall t ht s := by rw [Frame.pull,f.at_wall,w t ht]
  outer t ht s :=
    T.global p w hρ hB hab ht (T.chart_mem s ⟨mul_nonneg (by norm_num) T.depth.le,le_rfl⟩)
  pde t ht x d hd := by
    have hin := fun s => fun y => fun hy : y ∈ Ioo 0 (2*δ) =>
      T.inner s y (Ioo_subset_Ioc_self hy)
    exact ⟨f.jet p hin ht x hd, f.coordinate_equation p hin ht x hd
      (T.regular x d (Ioo_subset_Icc_self hd))⟩

theorem core_bound (p : ClassicalFlow A Y b e ρ u) (w : BoundaryData f u a b e ρ)
    (hρ : ρ ∈ Ioo 0 δ) (hB : 0 ≤ B) (ha : ∀ s, |a s| ≤ B)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B)
    (hab : ∀ s, ∀ t ∈ Icc (0:ℝ) 1, |a s * b t| ≤ B)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (h : ∀ s, ∀ d ∈ Icc 0 (2*δ), f.total Y s d ≤ B)
    {t : ℝ} (ht : t ∈ Icc (e-ρ^2) e) {x : Plane} (hx : x ∈ E) :
    |u t x| ≤ (2*(B+B^2) * exp (B+B^2+1)) * exp (-(δ/ρ)) / ρ := by
  have hs := T.slot p w hρ.1 hB hab hY h
  have hp := (hs.packet hρ.1 (hρ.2.le.trans T.small) hB ha hb).passive f.length
  have hρ' := hρ.1
  refine (p.restrict T.core_subset).bound T.core (by positivity) ?_ ht hx
  intro q hq y hy
  obtain ⟨s,rfl⟩ := T.core_wall hy
  have hh : phase e ρ q ∈ Icc (0:ℝ) 1 := by
    unfold phase
    constructor <;> field_simp <;> linarith [hq.1,hq.2]
  have he := hp.decay hh s (div_nonneg T.depth.le hρ.1.le) le_rfl
  have hq' : clock e ρ (phase e ρ q) = q := by unfold clock phase; field_simp; ring
  rw [scaled,hq',mul_div_cancel₀ δ hρ.1.ne',Frame.pull,abs_mul,abs_of_pos hρ.1,
    mul_comm ρ] at he
  exact (le_div_iff₀ hρ.1).mpr he

end Tube
end SingleControl.Pulse.Cartesian
