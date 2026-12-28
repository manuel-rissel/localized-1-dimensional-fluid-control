module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionGroup
public import ControlFoundations.AdjointHomogeneous

/-!
# The linearized Euler group for arbitrary signed times

Normalization by the background field realizes any real time on the unit
interval. To differentiate away from zero, choose a single longer interval
of the same sign. At zero the derivatives from the two signs agree. The
group law follows from uniqueness on the normalized interval.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionSigned

open Set FlowAnalysis PhysicalPhaseSpace RealSmoothSobolev TorusSobolev
open LinearizedVorticityOperator AdjointEvolution DistributionGroup
open CoreTransportSobolev AdjointDual DerivativeEnergyNorm
open PhysicalMean

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

def R (Y : SmoothField) (hY : Y ∈ solenoidalFields) (t : ℝ) (v : SmoothField) : SmoothField :=
  S (t • Y) (solenoidalFields.smul_mem t hY) v 1

theorem R_solenoidal (Y : SmoothField) (hY : Y ∈ solenoidalFields) (t : ℝ) (v : SmoothField) :
    R Y hY t v ∈ solenoidalFields :=
  S_solenoidal _ _ _ _

theorem R_mean (Y : SmoothField) (hY : Y ∈ solenoidalFields) (t : ℝ) (v : SmoothField) :
    physicalMean (R Y hY t v) = physicalMean v :=
  S_mean _ _ _ _

theorem R_map_add (Y : SmoothField) (hY : Y ∈ solenoidalFields) (t : ℝ)
    (v w : SmoothField) (hv : v ∈ solenoidalFields) (hw : w ∈ solenoidalFields) :
    R Y hY t (v+w) = R Y hY t v + R Y hY t w :=
  S_add _ _ _ _ hv hw _ (right_mem_Icc.mpr zero_le_one)

theorem R_map_smul (Y : SmoothField) (hY : Y ∈ solenoidalFields) (t c : ℝ)
    (v : SmoothField) (hv : v ∈ solenoidalFields) :
    R Y hY t (c • v) = c • R Y hY t v :=
  S_smul _ _ _ _ hv _ (right_mem_Icc.mpr zero_le_one)

theorem R_norm (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (m : ℕ) (t : ℝ) :
    ‖realize m (R Y hY t v)‖ ≤
      (Real.exp (rate m (t • Y) * 1) * comparisonConstant m) * ‖realize m v‖ :=
  S_norm _ _ _ hv _ _ (right_mem_Icc.mpr zero_le_one)

theorem R_eq_S (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : SmoothField) (hv : v ∈ solenoidalFields) :
    R Y hY t v = S Y hY v t := by
  have h := S_unique (t • Y) (solenoidalFields.smul_mem t hY) v hv
    (fun s => S Y hY v (t*s)) (by rw [mul_zero,S_initial Y hY v hv])
    (fun _ _ => S_solenoidal _ _ _ _) (AdjointHomogeneous.rescaled Y hY v hv t ht 0)
    1 (right_mem_Icc.mpr zero_le_one)
  rw [mul_one] at h
  exact h

theorem R_zero (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (hv : v ∈ solenoidalFields) : R Y hY 0 v = v := by
  rw [R_eq_S Y hY _ (left_mem_Icc.mpr zero_le_one) _ hv,S_initial Y hY v hv]

theorem R_mul (Y : SmoothField) (hY : Y ∈ solenoidalFields) (c t : ℝ) (v : SmoothField) :
    R Y hY (t*c) v = R (c • Y) (solenoidalFields.smul_mem c hY) t v := by
  have aux (A B : SmoothField) (hA : A ∈ solenoidalFields) (hB : B ∈ solenoidalFields)
      (e : A = B) : S A hA v 1 = S B hB v 1 := by subst A; rfl
  exact aux _ _ _ _ (mul_smul t c Y)

private theorem derivative_on (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (m : ℕ)
    (t c : ℝ) (hc : c ≠ 0) (ht : t / c ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun r => realize m (R Y hY r v))
      (-projectedMixed m Y (R Y hY t v) (smooth _) (smooth _) (periodic _) (periodic _))
      {r : ℝ | r / c ∈ Icc (0:ℝ) 1} t := by
  have he (r : ℝ) (hr : r / c ∈ Icc (0:ℝ) 1) :
      R Y hY r v = S (c • Y) (solenoidalFields.smul_mem c hY) v (r/c) := by
    rw [← R_eq_S _ _ _ hr _ hv,← R_mul,div_mul_cancel₀ _ hc]
  have hd := (S_hasDerivAt (c • Y) (solenoidalFields.smul_mem c hY) v hv m (t/c) ht).scomp
    t ((hasDerivAt_id' t).div_const c)
  rw [mixed_smul,← he t ht,smul_neg,smul_smul,div_mul_cancel₀ _ hc,one_smul] at hd
  exact hd.hasDerivWithinAt.congr (fun r hr => congrArg (realize m) (he r hr))
    (congrArg (realize m) (he t ht))

theorem R_hasDerivAt (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun r => realize m (R Y hY r v))
      (-projectedMixed m Y (R Y hY t v) (smooth _) (smooth _) (periodic _) (periodic _)) t := by
  by_cases ht : t = 0
  · subst t
    have hl := derivative_on Y hY v hv m 0 (-1) (by norm_num) (by norm_num)
    have hr := derivative_on Y hY v hv m 0 1 (by norm_num) (by norm_num)
    apply (hl.union hr).hasDerivAt
    apply Filter.mem_of_superset (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
    intro x hx
    rcases le_total x 0 with h|h
    · left
      change x / (-1) ∈ Icc (0:ℝ) 1
      rw [div_neg_eq_neg_div,div_one]
      exact ⟨neg_nonneg.mpr h,neg_le.mpr hx.1⟩
    · right
      change x / 1 ∈ Icc (0:ℝ) 1
      rw [div_one]
      exact ⟨h,hx.2⟩
  have he : t/(2*t) = 1/2 := by field_simp
  have hx : t/(2*t) ∈ Ioo (0:ℝ) 1 := by rw [he]; norm_num
  apply (derivative_on Y hY v hv m t (2*t) (mul_ne_zero two_ne_zero ht)
    (Ioo_subset_Icc_self hx)).hasDerivAt
  exact (continuousAt_id.div_const (2*t)).preimage_mem_nhds (Icc_mem_nhds hx.1 hx.2)

theorem R_add (Y : SmoothField) (hY : Y ∈ solenoidalFields) (s t : ℝ)
    (v : SmoothField) (hv : v ∈ solenoidalFields) :
    R Y hY (s+t) v = R Y hY s (R Y hY t v) := by
  have h := S_unique (s • Y) (solenoidalFields.smul_mem s hY) _ (R_solenoidal Y hY t v)
    (fun r => R Y hY (s*r+t) v) (by rw [mul_zero,zero_add])
    (fun _ _ => R_solenoidal _ _ _ _) (by
      intro r _
      have hd := (R_hasDerivAt Y hY v hv 0 (s*r+t)).scomp r
        (((hasDerivAt_id' r).const_mul s).add_const t)
      rw [mul_one,smul_neg,← mixed_smul] at hd
      exact hd)
    1 (right_mem_Icc.mpr zero_le_one)
  rw [mul_one] at h
  exact h.symm

end ControlFoundations.DistributionSigned
