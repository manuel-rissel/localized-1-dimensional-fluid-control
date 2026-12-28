module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionGroup
public import ControlFoundations.AdjointScalar
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The transpose of the scalar linearized Euler group

We use Sobolev-bounded functionals on the smooth scalar tests. For each
time, the evolved functional on solenoidal velocities has a
norm-preserving extension to the ambient real Sobolev space. The
extension is immaterial on smooth solenoidal fields. Its uniform bound
is useful for differentiating pairings with time-dependent test functions.
Commutation on smooth initial data puts the generator on the test
argument of the transposed equation.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionTranspose

open Set FlowAnalysis PhysicalPhaseSpace RealSmoothSobolev TorusSobolev
open AdjointEvolution AdjointScalar DistributionGroup
open LinearizedVorticityOperator PhysicalMean DerivativeEnergyNorm

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

variable (m : ℕ) (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ)

private def representative (x : smoothStates m) : SmoothField :=
  Classical.choose ((mem_smoothStates_iff m x.val).mp x.property)

private theorem representative_div (x : smoothStates m) :
    representative m x ∈ solenoidalFields :=
  (Classical.choose_spec ((mem_smoothStates_iff m x.val).mp x.property)).1

private theorem representative_eq (x : smoothStates m) :
    realize m (representative m x) = x.val :=
  (Classical.choose_spec ((mem_smoothStates_iff m x.val).mp x.property)).2

private def restricted (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : smoothStates m →ₗ[ℝ] ℝ where
  toFun x := L (realize m (S Y hY (representative m x) t))
  map_add' x y := by
    have h : representative m (x + y) = representative m x + representative m y := by
      apply realize_injective m
      rw [map_add,representative_eq,representative_eq,representative_eq]
      rfl
    rw [h,S_add Y hY _ _ (representative_div m x) (representative_div m y) t ht,
      map_add,map_add]
  map_smul' c x := by
    have h : representative m (c • x) = c • representative m x := by
      apply realize_injective m
      rw [map_smul,representative_eq,representative_eq]
      rfl
    rw [h,S_smul Y hY _ _ (representative_div m x) t ht,map_smul,map_smul]
    rfl

def bound : ℝ := ‖L‖ * (Real.exp (AdjointDual.rate m Y * 1) * comparisonConstant m)

theorem bound_nonneg : 0 ≤ bound m Y L :=
  mul_nonneg (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (comparisonConstant_nonneg m))

private theorem restricted_bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : smoothStates m) :
    ‖restricted m Y hY L t ht x‖ ≤ bound m Y L * ‖x‖ := by
  have h := S_norm Y hY (representative m x) (representative_div m x) m t ht
  rw [representative_eq] at h
  unfold bound
  rw [mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg L))

theorem extension_exists (t : ℝ) :
    ∃ B : Sobolev (m:ℝ) →L[ℝ] ℝ, ‖B‖ ≤ bound m Y L ∧
      ∀ _ : t ∈ Icc (0:ℝ) 1, ∀ z : SmoothField, z ∈ solenoidalFields →
        B (realize m z) = L (realize m (S Y hY z t)) := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · let R := restricted m Y hY L t ht
    have hR := restricted_bound m Y hY L t ht
    obtain ⟨B,hB,hn⟩ := exists_extension_norm_eq (smoothStates m)
      (R.mkContinuous (bound m Y L) hR)
    refine ⟨B,hn.trans_le (R.mkContinuous_norm_le (bound_nonneg _ _ _) hR),?_⟩
    intro _ z hz
    let x : smoothStates m := ⟨realize m z,realize_mem_smoothStates m z hz⟩
    have hx : representative m x = z := realize_injective m (representative_eq m x)
    change B x.val = _
    rw [hB]
    change L (realize m (S Y hY (representative m x) t)) = _
    rw [hx]
  · exact ⟨0,by rw [norm_zero]; exact bound_nonneg _ _ _, fun h => (ht h).elim⟩

/-- Only the restriction to solenoidal smooth velocities on the unit time
interval enters the transpose. -/
def adjoint (t : ℝ) : Sobolev (m:ℝ) →L[ℝ] ℝ :=
  Classical.choose (extension_exists m Y hY L t)

theorem adjoint_apply (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : SmoothField)
    (hz : z ∈ solenoidalFields) :
    adjoint m Y hY L t (realize m z) = L (realize m (S Y hY z t)) :=
  (Classical.choose_spec (extension_exists m Y hY L t)).2 ht z hz

theorem adjoint_bound : ∃ C, ∀ t ∈ Icc (0:ℝ) 1, ‖adjoint m Y hY L t‖ ≤ C :=
  ⟨bound m Y L,fun t _ => (Classical.choose_spec (extension_exists m Y hY L t)).1⟩

def path (t : ℝ) : scalars →ₗ[ℝ] ℝ := psi m (adjoint m Y hY L t)

theorem path_apply (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (q : scalars) :
    path m Y hY L t q = L (realize m (S Y hY (velocity q) t)) :=
  adjoint_apply m Y hY L t ht _ (velocity_div q)

theorem path_initial : path m Y hY L 0 = psi m L := by
  apply LinearMap.ext
  intro q
  rw [path_apply _ _ _ _ _ (left_mem_Icc.mpr zero_le_one),S_initial Y hY _ (velocity_div _)]
  rfl

theorem path_bound (t : ℝ) (q : scalars) :
    ‖path m Y hY L t q‖ ≤ bound m Y L * (2 * ‖realize m (encode q)‖) :=
  (psi_bound m (adjoint m Y hY L t) q).trans (mul_le_mul_of_nonneg_right
    (Classical.choose_spec (extension_exists m Y hY L t)).1 (by positivity))

theorem adjoint_derivWithin (z : SmoothField) (hz : z ∈ solenoidalFields)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun s => adjoint m Y hY L s (realize m z))
      (adjoint m Y hY L t (realize m (-mixed Y z))) (Icc (0:ℝ) 1) t := by
  rw [adjoint_apply m Y hY L t ht _ (solenoidalFields.neg_mem (mixed_divergence Y z))]
  have hd := L.hasFDerivAt.comp_hasDerivAt t (generator Y hY z hz m t ht)
  exact hd.hasDerivWithinAt.congr
    (fun s hs => adjoint_apply m Y hY L s hs z hz) (adjoint_apply m Y hY L t ht z hz)

/-- The scalar distributional derivative, including the two one-sided
endpoint derivatives, tested against any fixed smooth scalar q. -/
theorem path_derivWithin (q : scalars) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun s => path m Y hY L s q)
      (path m Y hY L t (curl (-mixed Y (velocity q)))) (Icc (0:ℝ) 1) t := by
  have hm : velocity (curl (-mixed Y (velocity q))) = -mixed Y (velocity q) := by
    rw [map_neg,map_neg]
    exact congrArg Neg.neg (SmoothVelocityHodge.biot_curl _ (mixed_divergence _ _)
      (mixed_mean_zero Y _ hY (velocity_div q)))
  change HasDerivWithinAt _ (adjoint m Y hY L t
    (realize m (velocity (curl (-mixed Y (velocity q)))))) _ _
  rw [hm]
  exact adjoint_derivWithin m Y hY L _ (velocity_div q) t ht

theorem path_deriv (q : scalars) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => path m Y hY L s q)
      (path m Y hY L t (curl (-mixed Y (velocity q)))) t :=
  (path_derivWithin m Y hY L q t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

end ControlFoundations.DistributionTranspose

