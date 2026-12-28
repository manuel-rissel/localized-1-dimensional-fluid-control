module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicConvolution

@[expose] public section

/-!
# Genuine lattice unfolding over unit fundamental cells

An explicit integer-lattice translation action has a proved half-open unit
square as its fundamental domain. The fundamental-domain integral theorem,
absolute integrability, and the actual finite lattice support then identify
the integral of a compactly supported function with the cell integral of its
periodization. In particular, no small-packet radius condition is needed.
-/

noncomputable section

namespace FlowAnalysis.PeriodizationUnfolding

open Set MeasureTheory Periodization
open scoped Topology ENNReal

abbrev Plane := ℝ × ℝ
abbrev Lattice := ℤ × ℤ

private local instance latticeAction : AddAction Lattice Plane where
  vadd n p := shift 1 n + p
  zero_vadd p := by
    change shift 1 0 + p = p
    simp
  add_vadd m n p := by
    change shift 1 (m + n) + p = shift 1 m + (shift 1 n + p)
    simp only [shift_add, add_assoc]

private local instance latticeMeasurableVAdd : MeasurableVAdd Lattice Plane where
  measurable_const_vadd _n := measurable_const.add measurable_id
  measurable_vadd_const _p := (measurable_of_countable (shift 1)).add measurable_const

private local instance latticeInvariant : VAddInvariantMeasure Lattice Plane (volume : Measure Plane) where
  measure_preimage_vadd n s _hs := measure_preimage_add volume (shift 1 n) s

/-- The concrete half-open square used to partition the whole plane. -/
def halfOpenCell (a b : ℝ) : Set Plane := Ioc a (a + 1) ×ˢ Ioc b (b + 1)

private theorem halfOpenCell_fundamental (a b : ℝ) :
    IsAddFundamentalDomain Lattice (halfOpenCell a b) (volume : Measure Plane) := by
  apply IsAddFundamentalDomain.mk' (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet
  rintro ⟨x, y⟩
  obtain ⟨m, hm, hmu⟩ := existsUnique_add_zsmul_mem_Ioc (by norm_num : (0 : ℝ) < 1) x a
  obtain ⟨n, hn, hnu⟩ := existsUnique_add_zsmul_mem_Ioc (by norm_num : (0 : ℝ) < 1) y b
  refine ⟨(m, n), ?_, ?_⟩
  · change (shift 1 (m, n) + (x, y)) ∈ Ioc a (a + 1) ×ˢ Ioc b (b + 1)
    simpa only [shift, one_mul, Prod.fst_add, Prod.snd_add, mem_prod_eq,
      zsmul_eq_mul, mul_one, add_comm] using And.intro hm hn
  · rintro ⟨r, s⟩ hrs
    change (shift 1 (r, s) + (x, y)) ∈ Ioc a (a + 1) ×ˢ Ioc b (b + 1) at hrs
    apply Prod.ext
    · apply hmu
      simpa only [shift, one_mul, Prod.fst_add, zsmul_eq_mul, mul_one, add_comm] using hrs.1
    · apply hnu
      simpa only [shift, one_mul, Prod.snd_add, zsmul_eq_mul, mul_one, add_comm] using hrs.2

/-- Actual lattice unfolding on any translated half-open unit square. The
sum/integral interchange follows from absolute integrability on the plane. -/
theorem integral_periodize_halfOpenCell {f : Plane → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (a b : ℝ) :
    (∫ p in halfOpenCell a b, periodize 1 f p) = ∫ p, f p := by
  have hint : Integrable f := hf.integrable_of_hasCompactSupport hc
  have hfund := halfOpenCell_fundamental a b
  calc
    _ = ∫ p in halfOpenCell a b, ∑' n : Lattice, f (n +ᵥ p) := by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
      intro p hp
      change (∑ᶠ n : Lattice, f (p + shift 1 n)) = ∑' n : Lattice, f (shift 1 n + p)
      simp_rw [add_comm (shift 1 _) p]
      exact (tsum_eq_finsum (finite_support_periodization (by norm_num) hc p)).symm
    _ = ∑' n : Lattice, ∫ p in halfOpenCell a b, f (n +ᵥ p) := by
      apply integral_tsum
      · intro n
        exact ((hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable).restrict
      · rw [← hfund.lintegral_eq_tsum'' (fun p => ‖f p‖ₑ)]
        exact ne_of_lt hint.2
    _ = ∫ p, f p := (hfund.integral_eq_tsum'' f hint).symm

/-- Replacing the half-open cell by its closed square changes no integral. -/
theorem integral_halfOpenCell_eq_closedCell (f : Plane → ℝ) (a b : ℝ) :
    (∫ p in halfOpenCell a b, f p) = ∫ p in Icc (a, b) (a + 1, b + 1), f p := by
  rw [halfOpenCell, Icc_prod_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.prod_restrict]
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := a) (b := a + 1)),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := b) (b := b + 1))]

/-- General compact-packet integral preservation, with no restriction on
support size relative to the period. -/
theorem integral_periodize_closedCell {f : Plane → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (a b : ℝ) :
    (∫ p in Icc (a, b) (a + 1, b + 1), periodize 1 f p) = ∫ p, f p := by
  rw [← integral_halfOpenCell_eq_closedCell]
  exact integral_periodize_halfOpenCell hf hc a b

/-- Multiplication by a lattice-periodic function commutes with periodization.
This is different from periodizing the product of two arbitrary packets. -/
theorem periodize_mul_periodic (g f : Plane → ℝ)
    (hg : ∀ p n, g (p + shift 1 n) = g p) (p : Plane) :
    periodize 1 (fun y => g y * f y) p = g p * periodize 1 f p := by
  unfold periodize
  simp_rw [hg]
  exact (mul_finsum (fun n : Lattice => f (p + shift 1 n)) (g p)).symm

/-- The actual unfolding identity with a periodic multiplier. Compact
support supplies all integrability required on the full plane. -/
theorem integral_periodic_mul_eq_cell (g f : Plane → ℝ)
    (hg : Continuous g) (hperiodic : ∀ p n, g (p + shift 1 n) = g p)
    (hf : Continuous f) (hc : HasCompactSupport f) (a b : ℝ) :
    (∫ p, g p * f p) =
      ∫ p in Icc (a, b) (a + 1, b + 1), g p * periodize 1 f p := by
  rw [← integral_periodize_closedCell (hg.fun_mul hf) hc.mul_left a b]
  apply setIntegral_congr_fun measurableSet_Icc
  intro p hp
  exact periodize_mul_periodic g f hperiodic p

/-- A periodic planar convolution against a compact kernel is the actual
cell convolution against the periodized kernel. -/
theorem periodic_convolution_eq_cell (g K : Plane → ℝ)
    (hg : Continuous g) (hperiodic : ∀ p n, g (p + shift 1 n) = g p)
    (hK : Continuous K) (hc : HasCompactSupport K) (x : Plane) (a b : ℝ) :
    Concentration.testConvolution g K volume x =
      ∫ y in Icc (a, b) (a + 1, b + 1), g (x - y) * periodize 1 K y := by
  apply integral_periodic_mul_eq_cell (fun y => g (x - y)) K
    (hg.comp (continuous_const.sub continuous_id)) ?_ hK hc a b
  intro p n
  have heq : x - (p + shift 1 n) + shift 1 n = x - p := by abel
  simpa only [heq] using (hperiodic (x - (p + shift 1 n)) n).symm

/-- The actual periodization of a compact planar convolution equals the
cell convolution of the two actual periodized functions. -/
theorem periodize_convolution_eq_cell {φ K : Plane → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hK : Continuous K) (hcK : HasCompactSupport K) (x : Plane) (a b : ℝ) :
    periodize 1 (Concentration.testConvolution φ K volume) x =
      ∫ y in Icc (a, b) (a + 1, b + 1),
        periodize 1 φ (x - y) * periodize 1 K y := by
  rw [PeriodicConvolution.periodize_testConvolution (by norm_num : (0 : ℝ) < 1)
    hcφ hφ (hK.integrable_of_hasCompactSupport hcK) hcK]
  exact periodic_convolution_eq_cell (periodize 1 φ) K
    (contDiff_periodize (by norm_num) hcφ hφ).continuous
    (fun p n => periodize_shift 1 φ p n) hK hcK x a b

end FlowAnalysis.PeriodizationUnfolding
