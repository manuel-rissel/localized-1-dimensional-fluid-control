module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionTranspose
public import FlowAnalysis.SobolevJetComparison

/-!
# Finite distribution order on smooth scalar tests

The uniform Sobolev estimate on the transposed group gives a bound
by the supremum of the actual Fréchet derivatives of the test up
to the same order on one unit cell. In particular the time slices
define distributions of a uniformly bounded finite order.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionAction

open Set MeasureTheory FlowAnalysis PhysicalPhaseSpace RealSmoothSobolev TorusSobolev
open SobolevJetComparison Periodization PeriodicJetPullback DifferentiatedPullback
open AdjointScalar DistributionTranspose

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

abbrev Plane := ℝ × ℝ

def liftFirst : ℝ →ₗᵢ[ℝ] Plane where
  toLinearMap := LinearMap.inl ℝ ℝ ℝ
  norm_map' a := by
    change ‖(a,(0:ℝ))‖ = ‖a‖
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]

theorem derivative_norm (q : scalars) (j : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ j (encode q : Plane → Plane) x‖ =
    ‖iteratedFDeriv ℝ j (q : Plane → ℝ) x‖ :=
  liftFirst.norm_iteratedFDeriv_comp_left (contDiff_infty.mp q.property.1 j).contDiffAt le_rfl

/-- Scalar tests with a common bound on all derivatives through order m. -/
def TestBound (m : ℕ) (q : scalars) (M : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ m → ∀ x ∈ cell 1, ‖iteratedFDeriv ℝ j (q : Plane → ℝ) x‖ ≤ M

theorem sobolev_bound (m : ℕ) (q : scalars) (M : ℝ) (hM : 0 ≤ M)
    (hq : TestBound m q M) :
    ‖realize m (encode q)‖ ≤ Real.sqrt (6 * 3 ^ m * ((m:ℝ)+1)) * M := by
  have hj (j : ℕ) (h : j ∈ Finset.range (m+1)) :
      (∫ x in cell 1, ‖iteratedFDeriv ℝ j (encode q : Plane → Plane) x‖ ^ 2) ≤ M^2 := by
    have hi : IntegrableOn (fun _ : Plane => M^2) (cell 1) :=
      continuous_const.continuousOn.integrableOn_compact (isCompact_cell 1)
    have hh := setIntegral_mono_on
      (integrable_jet_derivative_sq j _ (smooth (encode q))) hi
      (isCompact_cell 1).measurableSet (fun x hx => by
        rw [derivative_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (hq j (Nat.le_of_lt_succ (Finset.mem_range.mp h)) x hx) 2)
    rwa [setIntegral_const,PeriodicSobolev.cell_volume_real zero_lt_one,one_pow,one_smul] at hh
  have hb : physicalJetEnergy m (encode q) ≤ ((m:ℝ)+1) * M^2 := by
    unfold physicalJetEnergy jetEnergy
    refine (Finset.sum_le_sum hj).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have h := (sobolev_sq_le_physicalJetEnergy m _ (smooth (encode q)) (periodic _)).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  exact h

/-- The finite-order criterion in periodic coordinates. -/
def OrderAtMost (m : ℕ) (D : scalars →ₗ[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q M, 0 ≤ M → TestBound m q M → ‖D q‖ ≤ C * M

variable (m : ℕ) (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ)

theorem finite_order_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t q M, 0 ≤ M → TestBound m q M → ‖path m Y hY L t q‖ ≤ C * M := by
  have hc := bound_nonneg m Y L
  refine ⟨bound m Y L * (2 * Real.sqrt (6 * 3 ^ m * ((m:ℝ)+1))),by positivity,?_⟩
  intro t q M hM hq
  refine (path_bound m Y hY L t q).trans ?_
  rw [mul_assoc, mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sobolev_bound m q M hM hq) zero_le_two) hc

theorem finite_order (t : ℝ) : OrderAtMost m (path m Y hY L t) := by
  obtain ⟨C,hC,h⟩ := finite_order_uniform m Y hY L
  exact ⟨C,hC,h t⟩

end ControlFoundations.DistributionAction

