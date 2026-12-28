module
public import SingleControl.CalibrationPrefix
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic.Linarith

/-! # Uniform convergence of the packet's time coefficients on the occupied cells -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

open SingleControl.Pulse.ListData

variable {a b h t : ℝ} {n : ℕ}

/-- The j-th sample is held on the entire half-open cell. -/
def heldCoefficient (a h : ℝ) (s : Fin n → ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, (Ioc (a+h*j.val) (a+h*j.val+h)).indicator (fun _ => β (s j)) t

private theorem in_cell (hn : a + n*h = b) (ht : t ∈ Ioc a b) :
    ∃ j : Fin n, t ∈ Ioc (a+h*j.val) (a+h*j.val+h) := by
  have h₁ := Ioc_subset_biUnion_Ioc n (fun i => a+h*i)
    (show t ∈ Ioc (a+h*(↑(0:ℕ))) (a+h*n) from by simpa [mul_comm h,hn] using ht)
  obtain ⟨i,hi,h'⟩ := mem_iUnion₂.mp h₁
  exact ⟨⟨i,Finset.mem_range.mp hi⟩,by simpa [mul_add,add_assoc] using h'⟩

private theorem separate_cell (hh : 0 < h) (i j : Fin n)
    (hi : t ∈ Ioc (a+h*i.val) (a+h*i.val+h))
    (hj : t ∈ Ioc (a+h*j.val) (a+h*j.val+h)) (hlt : i < j) : False := by
  have hn : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hlt)
  linarith [hi.2,hj.1,mul_le_mul_of_nonneg_left hn hh.le]

theorem heldCoefficient_value (hh : 0 < h) (s : Fin n → ℝ) (β : ℝ → ℝ) (j : Fin n)
    (ht : t ∈ Ioc (a+h*j.val) (a+h*j.val+h)) :
    heldCoefficient a h s β t = β (s j) := by
  rw [heldCoefficient,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),indicator_of_mem ht]
  intro i _ hij
  apply indicator_of_notMem
  intro hi
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact separate_cell hh _ _ hi ht hlt
  exact separate_cell hh _ _ ht hi hlt

theorem heldCoefficient_mem (a b h : ℝ) (s : Fin n → ℝ) (β : ℝ → ℝ) :
    MemLp (heldCoefficient a h s β) 2 (volume.restrict (Ioc a b)) := by
  exact memLp_finsetSum Finset.univ (f := fun j : Fin n =>
    (Ioc (a+h*j.val) (a+h*j.val+h)).indicator (fun _ => β (s j)))
    (fun i _ => (memLp_const _).indicator measurableSet_Ioc)

theorem heldCoefficient_uniform {N : ℕ → ℕ} {h : ℕ → ℝ} {s : ∀ i, Fin (N i) → ℝ}
    {β : ℝ → ℝ} {β' : ℕ → ℝ → ℝ}
    (ht : Tendsto h atTop (𝓝[>] 0)) (hn : ∀ᶠ i in atTop, a + N i*h i = b)
    (hs : ∀ᶠ i in atTop, ∀ j, s i j ∈ Ioc (a+h i*j.val) (a+h i*j.val+h i))
    (hc : Continuous β) (hu : TendstoUniformlyOn β' β atTop (Icc a b)) :
    TendstoUniformlyOn (fun i => heldCoefficient a (h i) (s i) (β' i)) β atTop (Ioc a b) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨d,hd,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn
      (s := Icc a b))) _ (half_pos he)
  have h₀ := (tendsto_nhdsWithin_iff.mp ht).1
  filter_upwards [hn,hs,ht.eventually self_mem_nhdsWithin,h₀.eventually (gt_mem_nhds hd),
    Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos he)] with i hi hs' hp hi' hh
  intro t hmem
  obtain ⟨j,hj⟩ := in_cell hi hmem
  have h₁ := hs' j
  have h₂ := interval_subset (show 0 < h i from hp) hi.le j (Ioc_subset_Icc_self h₁)
  rw [heldCoefficient_value hp _ _ j hj]
  have h₃ : dist t (s i j) < d := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hj.1,hj.2,h₁.1,h₁.2]
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hf _ (Ioc_subset_Icc_self hmem) _ h₂ h₃) (hh _ h₂)).trans_eq (add_halves ε))

end SingleControl.Calibration
