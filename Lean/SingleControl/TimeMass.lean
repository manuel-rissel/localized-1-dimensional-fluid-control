module
public import SingleControl.TimeMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The padded signal has prescribed mass, support and primitive bound -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.JointWall
open scoped Topology ContDiff
variable {d a w σ : ℝ} {f : ℝ → ℝ}

theorem Density.control (h : Density f) (w : ℝ) (hd : 0 < d) {r : Margin d} (hr : 0 < r.val) :
    Control d d (padded f w d r) := by
  have hs : tsupport (padded f w d r) ⊆ Icc r.val (d-r.val) :=
    closure_minimal ((h.support_pad w hd r).trans Ioo_subset_Icc_self) isClosed_Icc
  refine ⟨h.smooth_pad w r,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
  rw [sub_self]
  exact hs.trans (Icc_subset_Ioo hr (sub_lt_self d hr))

theorem Density.pad_mass (h : Density f) (w : ℝ) (hd : 0 < d) (r : Margin d) :
    Pulse.primitive (padded f w d r) d = w := by
  have hs := h.support_pad w hd r
  have hi : Function.support (padded f w d r) ⊆ Ioc 0 d :=
    hs.trans (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc r.property.1 (sub_le_self d r.property.1)))
  rw [Pulse.primitive,intervalIntegral.integral_eq_integral_of_support_subset hi,
    ← intervalIntegral.integral_eq_integral_of_support_subset (hs.trans Ioo_subset_Ioc_self)]
  unfold padded
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right
    (fun t => f (t / span d r)),intervalIntegral.integral_comp_div f (span_pos hd r).ne',
    sub_self,zero_div,show d - r.val - r.val = span d r by unfold span; ring,
    div_self (span_pos hd r).ne',h.mass,smul_eq_mul,mul_one,div_mul_cancel₀ _ (span_pos hd r).ne']

theorem Density.pad_bound (h : Density f) (w : ℝ) (hd : 0 < d) (r : Margin d)
    (t : ℝ) (ht : t ∈ Icc 0 d) : |Pulse.primitive (padded f w d r) t| ≤ |w| := by
  have he (s) : |padded f w d r s| = padded f |w| d r s := by
    rw [padded,padded,abs_mul,abs_div,abs_of_pos (span_pos hd r),abs_of_nonneg (h.nn _)]
  have hmass := h.pad_mass |w| hd r
  rw [Pulse.primitive,intervalIntegral.integral_of_le hd.le] at hmass
  rw [Pulse.primitive,intervalIntegral.integral_of_le ht.1]
  refine (abs_integral_le_integral_abs).trans ?_
  simp_rw [he]
  refine le_trans ?_ hmass.le
  exact setIntegral_mono_set (h.smooth_pad |w| r).continuous.integrableOn_Ioc
    (.of_forall fun t => (he t).symm ▸ abs_nonneg _)
    (.of_forall (Ioc_subset_Ioc_right ht.2))

end SingleControl.Reversal
