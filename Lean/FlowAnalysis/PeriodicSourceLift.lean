module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodizationUnfolding
public import FlowAnalysis.LocalCoreTransport

@[expose] public section

/-!
# A fixed compact smooth lift of every smooth periodic field

A single nonnegative compact smooth function is normalized by its actual
lattice periodization.  Every point has a translate in the unit square,
so the denominator is at least one.  The resulting compact function has
periodization exactly one.  Multiplying any periodic field by this fixed
function gives a compact source whose genuine periodization is the field.
This construction preserves joint smoothness in any additional parameters.
-/

noncomputable section

namespace FlowAnalysis.PeriodicSourceLift

open Set MeasureTheory Periodization LocalCoreTransport PeriodicVortices

abbrev Plane := ℝ × ℝ

def coveringBump : ContDiffBump (0 : Plane) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem exists_shift_norm_le_one (p : Plane) :
    ∃ n : Lattice, ‖p + shift 1 n‖ ≤ 1 := by
  refine ⟨(-⌊p.1⌋, -⌊p.2⌋), ?_⟩
  have h₁ := Int.floor_le p.1
  have h₂ := Int.lt_floor_add_one p.1
  have h₃ := Int.floor_le p.2
  have h₄ := Int.lt_floor_add_one p.2
  simp only [Prod.norm_def, shift, Prod.fst_add, Prod.snd_add, one_mul,
    Int.cast_neg, Real.norm_eq_abs, max_le_iff, abs_le]
  constructor <;> constructor <;> linarith

theorem one_le_periodize_coveringBump (p : Plane) :
    1 ≤ periodize 1 coveringBump p := by
  classical
  obtain ⟨n, hn⟩ := exists_shift_norm_le_one p
  have hv : coveringBump (p + shift 1 n) = 1 := by
    apply coveringBump.one_of_mem_closedBall
    change dist (p + shift 1 n) 0 ≤ 2
    rw [dist_zero_right]
    linarith
  let S := (finite_support_periodization zero_lt_one coveringBump.hasCompactSupport p).toFinset
  have hS : Function.support (fun n : Lattice => coveringBump (p + shift 1 n)) ⊆
      (S : Set Lattice) := by
    intro n hn
    exact (finite_support_periodization zero_lt_one coveringBump.hasCompactSupport p).mem_toFinset.mpr hn
  have hnS : n ∈ S := hS (by simpa only [Function.mem_support, hv] using one_ne_zero)
  rw [periodize, finsum_eq_sum_of_support_subset _ hS]
  have hle := Finset.single_le_sum (fun i _ => coveringBump.nonneg' (p + shift 1 i)) hnS
  simpa only [hv] using hle

def partitionWeight (p : Plane) : ℝ :=
  coveringBump p / periodize 1 coveringBump p

theorem partitionWeight_contDiff : ContDiff ℝ (⊤ : ℕ∞) partitionWeight := by
  apply coveringBump.contDiff.div
    (contDiff_periodize zero_lt_one coveringBump.hasCompactSupport coveringBump.contDiff)
  intro p
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_periodize_coveringBump p))

theorem partitionWeight_nonneg (p : Plane) : 0 ≤ partitionWeight p :=
  div_nonneg coveringBump.nonneg (zero_le_one.trans (one_le_periodize_coveringBump p))

theorem partitionWeight_tsupport_subset : tsupport partitionWeight ⊆ tsupport coveringBump := by
  apply closure_mono
  intro p hp
  by_contra hn
  apply hp
  simp only [partitionWeight, Function.notMem_support.mp hn, zero_div]

theorem partitionWeight_hasCompactSupport : HasCompactSupport partitionWeight :=
  coveringBump.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    partitionWeight_tsupport_subset

theorem periodize_partitionWeight (p : Plane) : periodize 1 partitionWeight p = 1 := by
  have hn : periodize 1 coveringBump p ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_periodize_coveringBump p))
  change periodize 1 (fun y => coveringBump y * (periodize 1 coveringBump y)⁻¹) p = 1
  rw [periodize_mul_periodic 1 _ _ (fun y n => by rw [periodize_shift])]
  exact mul_inv_cancel₀ hn

def liftScalar (H : Plane → ℝ) (p : Plane) : ℝ := partitionWeight p * H p

theorem liftScalar_contDiff {H : Plane → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (liftScalar H) := partitionWeight_contDiff.mul hH

theorem liftScalar_hasCompactSupport (H : Plane → ℝ) : HasCompactSupport (liftScalar H) :=
  partitionWeight_hasCompactSupport.mul_right

theorem periodize_liftScalar (H : Plane → ℝ)
    (hp : ∀ p n, H (p + shift 1 n) = H p) (p : Plane) :
    periodize 1 (liftScalar H) p = H p := by
  change periodize 1 (fun y => partitionWeight y * H y) p = H p
  rw [periodize_mul_periodic 1 _ H hp, periodize_partitionWeight, one_mul]

def liftVector (H : Plane → Plane) (p : Plane) : Plane := partitionWeight p • H p

theorem liftVector_contDiff {H : Plane → Plane} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (liftVector H) := partitionWeight_contDiff.smul hH

theorem liftVector_tsupport_subset (H : Plane → Plane) :
    tsupport (liftVector H) ⊆ tsupport partitionWeight := by
  apply closure_mono
  intro p hp
  by_contra hn
  apply hp
  simp only [liftVector, Function.notMem_support.mp hn, zero_smul]

theorem liftVector_hasCompactSupport (H : Plane → Plane) : HasCompactSupport (liftVector H) :=
  partitionWeight_hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (liftVector_tsupport_subset H)

theorem periodize_liftVector (H : Plane → Plane)
    (hp : ∀ p n, H (p + shift 1 n) = H p) : periodizeVector 1 (liftVector H) = H := by
  funext p
  apply Prod.ext
  · exact periodize_liftScalar (fun y => (H y).1) (fun y n => congrArg Prod.fst (hp y n)) p
  · exact periodize_liftScalar (fun y => (H y).2) (fun y n => congrArg Prod.snd (hp y n)) p

theorem liftVector_joint_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Plane → Plane} (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : E × Plane => liftVector (H p.1) p.2) :=
  (partitionWeight_contDiff.comp contDiff_snd).smul hH

end FlowAnalysis.PeriodicSourceLift
