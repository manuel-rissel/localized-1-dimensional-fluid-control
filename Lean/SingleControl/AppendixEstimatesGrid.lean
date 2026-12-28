module
public import PDE.Analysis.Evolution.Gelfand.Triple
public import Boundary.GalerkinTime
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.Average

/-! Temporal control by bounded variation. The grid values may be chosen
independently anywhere in each cell, including away from any null set. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {E : Type*} [MetricSpace E] {u v : ℝ → E} {p q f : ℝ → ℝ}

def Oscillation (a b : ℝ) (u : ℝ → E) (p : ℝ → ℝ) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → dist (u y) (u x) ≤ p y - p x

def Variation (a b V : ℝ) (u : ℝ → E) : Prop :=
  ∃ p, Oscillation a b u p ∧ p b - p a ≤ V

theorem variation_of_bv (h : BoundedVariationOn u (Icc a b))
    (hv : (eVariationOn u (Icc a b)).toReal ≤ V) : Variation a b V u := by
  let p t := (eVariationOn u (Icc a b ∩ Icc a t)).toReal
  have hn : ∀ x y, eVariationOn u (Icc a b ∩ Icc x y) ≠ ⊤ :=
    fun _ _ => (lt_of_le_of_lt (eVariationOn.mono _ inter_subset_left) h.lt_top).ne
  refine ⟨p, ?_, ?_⟩
  · intro x y hx hxy hy
    have he := congrArg ENNReal.toReal (eVariationOn.Icc_add_Icc u hx hxy
      (show x ∈ Icc a b from ⟨hx,hxy.trans hy⟩))
    rw [ENNReal.toReal_add (hn _ _) (hn _ _)] at he
    have hd := ENNReal.toReal_mono (hn x y) (eVariationOn.edist_le u
      (show y ∈ Icc a b ∩ Icc x y from ⟨⟨hx.trans hxy,hy⟩,hxy,le_rfl⟩)
      ⟨⟨hx,hxy.trans hy⟩,le_rfl,hxy⟩)
    rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at hd
    unfold p
    linarith
  · exact (sub_le_self _ ENNReal.toReal_nonneg).trans (by simpa [p] using hv)

theorem Oscillation.cell (h : Oscillation a b u p) {x y t s : ℝ}
    (hx : a ≤ x) (hy : y ≤ b) (ht : t ∈ Icc x y) (hs : s ∈ Icc x y) :
    dist (u t) (u s) ≤ p y - p x := by
  have hp : MonotoneOn p (Icc x y) := fun r hr r' hr' hrr => sub_nonneg.mp
    (dist_nonneg.trans (h r r' (hx.trans hr.1) hrr (hr'.2.trans hy)))
  have hxy := ht.1.trans ht.2
  rcases le_total s t with hst|hts
  · exact (h s t (hx.trans hs.1) hst (ht.2.trans hy)).trans
      (sub_le_sub (hp ht (right_mem_Icc.mpr hxy) ht.2) (hp (left_mem_Icc.mpr hxy) hs hs.1))
  rw [dist_comm]
  exact (h t s (hx.trans ht.1) hts (hs.2.trans hy)).trans
    (sub_le_sub (hp hs (right_mem_Icc.mpr hxy) hs.2) (hp (left_mem_Icc.mpr hxy) ht ht.1))

theorem cell_bound (hu : Oscillation a b u p) (hv : Oscillation a b v q)
    (hf : ∀ᵐ t ∂volume.restrict (Icc a b), f t ≤ C * dist (u t) (v t)) (hc : 0 ≤ C)
    {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
    (hi : IntervalIntegrable f volume x y)
    (hs : ∃ s ∈ Icc x y, ∃ r ∈ Icc x y, dist (u s) (v r) ≤ η) :
    (∫ t in x..y, f t) ≤ (y-x) * (C * ((p y-p x) + (q y-q x) + η)) := by
  obtain ⟨s,hs,r,hr,h⟩ := hs
  rw [intervalIntegral.integral_of_le hxy,← integral_Icc_eq_integral_Ioc,
    ← smul_eq_mul,← Real.volume_real_Icc_of_le hxy,← setIntegral_const]
  apply integral_mono_ae (intervalIntegrable_iff_integrableOn_Icc_of_le hxy |>.mp hi)
    (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx hy) hf] with t ht hft
  refine hft.trans (mul_le_mul_of_nonneg_left ?_ hc)
  have h₁ := hu.cell hx hy ht hs
  have h₂ := hv.cell hx hy hr ht
  exact (dist_triangle4 (u t) (u s) (v r) (v t)).trans (by linarith)

end SingleControl.AppendixEstimates
