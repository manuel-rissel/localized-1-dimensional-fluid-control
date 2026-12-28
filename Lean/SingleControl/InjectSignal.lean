module
public import SingleControl.InjectCollar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Temporal packets and their primitives -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 360000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {d g ψ : Plane → ℝ} {r : ℝ} {φ : ℝ → ℝ} {V : Plane → Vec}


variable {a b : ℝ → ℝ}

def age (r t : ℝ) := 1-t/r^2
def signal (r : ℝ) (b : ℝ → ℝ) (t : ℝ) := b (age r t)/r
def signalSlope (r : ℝ) (b : ℝ → ℝ) (t : ℝ) := -deriv b (age r t)/r^3

theorem age_mem (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc 0 (r^2)) :
    age r t ∈ Icc (0:ℝ) 1 := by
  have hh : 0 ≤ t/r^2 := div_nonneg ht.1 (sq_nonneg _)
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity : 0 < r^2)).mpr ht.2),sub_le_self _ hh⟩

theorem signal_smooth (hb : ContDiff ℝ ∞ b) (r : ℝ) : ContDiff ℝ ∞ (signal r b) :=
  (hb.comp (contDiff_const.sub (contDiff_id.div_const (r^2)))).div_const r

theorem signal_support (hr : 0 < r) (hb : tsupport b ⊆ Ioo 0 1) :
    tsupport (signal r b) ⊆ Ioo 0 (r^2) := by
  have hc : Continuous (age r) := continuous_const.sub (continuous_id.div_const _)
  have h₁ : tsupport (signal r b) ⊆ tsupport (b ∘ age r) :=
    tsupport_comp_subset (g := fun x => x/r) (zero_div _) _
  intro t ht
  have hh := hb (tsupport_comp_subset_preimage b hc (h₁ ht))
  change 0 < 1-t/r^2 ∧ 1-t/r^2 < 1 at hh
  have hp : 0 < r^2 := by positivity
  exact ⟨by simpa using (lt_div_iff₀ hp).mp (show 0 < t/r^2 by linarith),
    (div_lt_one hp).mp (by linarith)⟩

theorem signal_pulse (hr : 0 < r) (hb : ContDiff ℝ ∞ b)
    (hs : tsupport b ⊆ Ioo 0 1) (hB : 0 ≤ B)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B ∧ |deriv b t| ≤ B) :
    Pulse r B (signal r b) (signalSlope r b) := by
  have hd := (smooth_deriv hb).continuous
  refine ⟨⟨?_,?_,?_⟩,hB,?_,?_⟩
  · exact image_eq_zero_of_notMem_tsupport
      (fun ht => lt_irrefl _ (signal_support hr hs ht).1)
  · intro t _
    have hc : HasDerivAt (age r) (-(1/r^2)) t :=
      ((hasDerivAt_id' t).div_const _).const_sub 1
    have he := (((hb.differentiable (by simp) (age r t)).hasDerivAt.comp t hc).div_const r)
    exact he.congr_deriv (by unfold signalSlope; field_simp)
  · have hc : Continuous (age r) := continuous_const.sub (continuous_id.div_const _)
    exact ((hd.comp hc).neg.div_const (r^3)).continuousOn
  · intro t ht
    rw [signal,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hm _ (age_mem hr ht)).1 hr.le
  · intro t ht
    rw [signalSlope,abs_div,abs_neg,abs_of_pos (by positivity : 0 < r^3)]
    exact div_le_div_of_nonneg_right (hm _ (age_mem hr ht)).2 (by positivity)

theorem Pulse.primitive (h : Pulse r B a b) (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc 0 (r^2)) :
    |∫ s in (0:ℝ)..t, a s| ≤ B*r := by
  have hp : ‖∫ s in (0:ℝ)..t, a s‖ ≤ B/r * |t-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht.1]
    intro s hs
    rw [Real.norm_eq_abs]
    exact h.value s ⟨hs.1.le,hs.2.trans ht.2⟩
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left ht.2 (div_nonneg h.nn hr.le)).trans_eq
    (by field_simp))

end SingleControl.Injection
