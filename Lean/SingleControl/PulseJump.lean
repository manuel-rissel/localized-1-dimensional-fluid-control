module

public import SingleControl.PulseSlotEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Velocity energy through an ordinary jump

A mixed energy estimate uses the small Dirichlet potential, gaining
the full first power of the radius in the pairing with the old fluid.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {ρ C : ℝ} {A : Set Plane} {ψ φ z p : Plane → ℝ}

theorem cauchy_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x| * |g x| ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ)*√(∫ x, g x ^ 2 ∂μ) := by
  have hpq : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := fun x => |f x|) (g := fun x => |g x|)
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hf.abs) (by rw [ENNReal.ofReal_ofNat]; exact hg.abs)
  simpa only [sqrt_eq_rpow,rpow_two,sq_abs] using he

theorem interior_lp (ha : IsCompact A) (h : ContinuousOn z A) :
    MemLp z 2 (volume.restrict (interior A)) :=
  (memLp_two_iff_integrable_sq ((h.mono interior_subset).aestronglyMeasurable
    isOpen_interior.measurableSet)).mpr
    (((h.pow 2).integrableOn_compact ha).mono_set interior_subset)

def size (A : Set Plane) (z : Plane → ℝ) := √(∫ x in interior A, z x ^ 2)

def kinetic (A : Set Plane) (ψ : Plane → ℝ) := ∫ x in interior A, gradPair ψ ψ x

theorem first_le_size (ha : IsCompact A) (hz : ContinuousOn z A) :
    (∫ x in interior A, |z x|) ≤ √(volume.real (interior A)) * size A z := by
  have he := cauchy_abs (interior_lp ha (continuousOn_const (c := (1:ℝ)))) (interior_lp ha hz)
  simpa [size,setIntegral_const] using he

theorem Energy.dual (h : Energy A ρ C ψ) (ha : IsCompact A) (hρ : 0 < ρ) (hc : 0 ≤ C)
    (hφ : ContDiff ℝ 2 φ) :
    |∫ x in interior A, gradPair ψ φ x| ≤ C*ρ*(√(volume.real (interior A))*size A (laplace φ)) :=
  (h.mixed φ hφ).trans (mul_le_mul_of_nonneg_left
    (first_le_size ha (laplace_continuous hφ).continuousOn) (by positivity))

theorem gradPair_continuous (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ) :
    Continuous (gradPair ψ φ) := by
  have hdψ := hψ.continuous_fderiv (by norm_num)
  have hdφ := hφ.continuous_fderiv (by norm_num)
  unfold gradPair
  fun_prop

theorem kinetic_add (ha : IsCompact A) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    kinetic A (φ+ψ) = kinetic A φ + 2*(∫ x in interior A, gradPair ψ φ x) + kinetic A ψ := by
  have he : ∀ x, gradPair (φ+ψ) (φ+ψ) x =
      gradPair φ φ x + 2*gradPair ψ φ x + gradPair ψ ψ x := by
    intro x
    simp [gradPair,fderiv_add (hφ.differentiable (by norm_num) x) (hψ.differentiable (by norm_num) x)]
    ring
  have h1 := interior_integrable ha (gradPair_continuous hφ hφ)
  have h2 := (interior_integrable ha (gradPair_continuous hψ hφ)).const_mul (2:ℝ)
  have h3 := interior_integrable ha (gradPair_continuous hψ hψ)
  have h12 : IntegrableOn (fun x => gradPair φ φ x + 2*gradPair ψ φ x) (interior A) := h1.add h2
  unfold kinetic
  simp_rw [he]
  rw [integral_add h12 h3,integral_add h1 h2,integral_const_mul]

theorem Stream.size_eq (h : Stream A z φ) : size A (laplace φ) = size A z := by
  unfold size
  congr 1
  exact setIntegral_congr_fun isOpen_interior.measurableSet
    (fun x hx => by rw [h.source x hx])

/-- Bound the actual change of kinetic energy for the unmoved packet. -/
theorem Energy.jump (h : Energy A ρ C ψ) (ha : IsCompact A) (hρ : 0 < ρ) (hc : 0 ≤ C)
    (hφ : Stream A z φ) (hψ : Stream A p ψ) :
    |kinetic A (φ+ψ) - kinetic A φ| ≤
      C*ρ*(2*√(volume.real (interior A))*size A z+1) := by
  have hd := h.dual ha hρ hc hφ.regular
  rw [hφ.size_eq] at hd
  have hj : 0 ≤ kinetic A ψ := integral_nonneg (fun x => by
    unfold gradPair
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have he : kinetic A ψ ≤ C*ρ := h.velocity
  rw [kinetic_add ha hφ.regular hψ.regular]
  rw [abs_le] at hd ⊢
  constructor <;> linarith

end SingleControl.Pulse.Cartesian
