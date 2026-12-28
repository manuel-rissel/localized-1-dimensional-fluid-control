module
public import SingleControl.Moment
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Regular inlet heights and the signs of tied branches -/
@[expose] public noncomputable section
namespace SingleControl.Inlet
open Set MeasureTheory Filter Planar.ArcControl LocalizedBoundary.Spatial
open scoped Topology ContDiff
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c)
  {φ : ℝ → ℝ} {t : ℝ}

/-- All preimages on the real line are tested, including ones outside
the small interval on which the trace was first detected. -/
def Regular (t : ℝ) : Prop := ∀ y, p.u y = t → deriv p.u y ≠ 0

theorem critical_null :
    volume (p.u '' {y | deriv p.u y = 0}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
  · intro y hy
    have h := ((p.smooth_u.differentiable (by simp)) y).hasDerivAt
    rw [show deriv p.u y = 0 from hy] at h
    simpa using h.hasFDerivAt.hasFDerivWithinAt (s := {y | deriv p.u y = 0})
  · intro y _
    change LinearMap.det (0 : ℝ →ₗ[ℝ] ℝ) = 0
    simp

theorem positive_preimage (ht : 0 < t) {y : ℝ} (hy : p.u y = t) : y ∈ Ioo 0 c.L :=
  by_contra fun hn => ht.ne ((p.in_off y hn).symm.trans hy)

theorem finite_level (ht : 0 < t) (hr : Regular p t) :
    {y | p.u y = t}.Finite := by
  have hk : IsCompact {y | p.u y = t} :=
    isCompact_Icc.of_isClosed_subset (isClosed_eq p.smooth_u.continuous continuous_const)
      (fun _ hy => Ioo_subset_Icc_self (positive_preimage p ht hy))
  apply hk.finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  intro y hy
  have dh := (p.smooth_u.hasStrictDerivAt (x := y) (by simp))
  have hj := dh.eventually_left_inverse (hr y hy)
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp hj
  refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hm,hy⟩)⟩
  intro x hx
  have he : p.u x = p.u y := Eq.trans hx.2 (Eq.symm hy)
  have hi : ∀ z ∈ U, dh.localInverse p.u (deriv p.u y) y (hr y hy) (p.u z) = z :=
    fun _ h => hu h
  exact (hi x hx.1).symm.trans ((congrArg _ he).trans (hi y hm))

theorem regular_level (hφ : Trace c φ) (h : Overlap p φ) :
    ∃ y ∈ Ioo (0:ℝ) c.L, φ y ≠ 0 ∧ 0 < p.u y ∧ Regular p (p.u y) ∧
      {z | p.u z = p.u y}.Finite := by
  obtain ⟨x,hx,hn⟩ := h
  have hd := p.smooth_u.hasStrictDerivAt (x := x) (by simp)
  have hm : Ioo 0 c.L ∩ Function.support φ ∈ 𝓝 x :=
    inter_mem (isOpen_Ioo.mem_nhds hx)
      (hφ.smooth.continuous.isOpen_support.mem_nhds (left_ne_zero_of_mul hn))
  have hi := image_mem_map (m := p.u) hm
  rw [hd.map_nhds_eq (right_ne_zero_of_mul hn)] at hi
  have hp := volume.measure_pos_of_mem_nhds hi
  obtain ⟨v,⟨y,⟨hy,hφy⟩,rfl⟩,hn⟩ :=
    not_subset.mp (show ¬ p.u '' (Ioo 0 c.L ∩ Function.support φ) ⊆ p.u '' {z | deriv p.u z = 0}
      from fun hh => hp.not_ge ((measure_mono hh).trans_eq (critical_null p)))
  have hr : Regular p (p.u y) := fun z hz he => hn ⟨z,he,hz⟩
  exact ⟨y,hy,hφy,p.in_pos y hy,hr,finite_level p (p.in_pos y hy) hr⟩

def weight (φ : ℝ → ℝ) (y : ℝ) :=
  φ y * deriv p.u y * |deriv p.u y|

theorem same_sign (h : ∀ y, 0 ≤ φ y) {x y : ℝ}
    (he : weight p φ x = weight p φ y) (hn : weight p φ x ≠ 0) :
    0 < deriv p.u x * deriv p.u y := by
  have hp : 0 < weight p φ x * weight p φ y := by rw [← he]; exact mul_self_pos.mpr hn
  have ht : 0 < (deriv p.u x * deriv p.u y) *
      (φ x * φ y * |deriv p.u x| * |deriv p.u y|) := by
    convert hp using 1
    unfold weight
    ring
  exact pos_of_mul_pos_left ht (by have := h x; have := h y; positivity)

theorem standard_regular :
    ∃ y ∈ Ioo (0:ℝ) c.L, 0 < p.u y ∧ Regular p (p.u y) ∧
      {z | p.u z = p.u y}.Finite ∧ weight p p.u y ≠ 0 ∧
      ∀ z, weight p p.u y = weight p p.u z → 0 < deriv p.u y * deriv p.u z := by
  obtain ⟨y,hy,hφ,hp,hr,hf⟩ := regular_level p (inlet_trace p) (standard_overlap p)
  have hn : weight p p.u y ≠ 0 :=
    mul_ne_zero (mul_ne_zero hφ (hr y rfl)) (abs_ne_zero.mpr (hr y rfl))
  exact ⟨y,hy,hp,hr,hf,hn,fun _ he => same_sign p (inlet_nonneg p) he hn⟩

end SingleControl.Inlet
