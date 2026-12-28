module
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distinct ages of one boundary shape

The moment matrix for ideal impulses is a row and column scaling of
a transposed Vandermonde matrix. Its determinant and the size of the
inverse are controlled on a whole neighbourhood. The resulting selector
is linear and continuous for any fixed realization in that neighbourhood.
-/
@[expose] public noncomputable section
namespace SingleControl.Ages
open Matrix Set Filter
open scoped Topology

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- s is the list of ages, C the positive half-line moments, and m the
integral of the common boundary shape. -/
def moments (s C : Fin n → ℝ) (m : ℝ) : Mat n :=
  of fun k j => C k * m * s j ^ ((k.val : ℝ) - 1/2)

theorem factor {s : Fin n → ℝ} (hs : ∀ j, 0 < s j) (C : Fin n → ℝ) (m : ℝ) :
    moments s C m =
      diagonal (fun i => C i * m) * (vandermonde s)ᵀ * diagonal (fun j => (Real.sqrt (s j))⁻¹) := by
  ext k j
  rw [mul_diagonal,diagonal_mul,transpose_apply,vandermonde_apply]
  unfold moments
  rw [of_apply,Real.rpow_sub (hs j),Real.rpow_natCast,Real.sqrt_eq_rpow,div_eq_mul_inv]
  ring

theorem invertible {s C : Fin n → ℝ} {m : ℝ} (hs : ∀ j, 0 < s j)
    (hsep : Function.Injective s) (hC : ∀ k, 0 < C k) (hm : m ≠ 0) :
    (moments s C m).det ≠ 0 := by
  rw [factor hs,det_mul,det_mul,det_transpose,det_diagonal,det_diagonal]
  exact mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hC i).ne' hm)
    (det_vandermonde_ne_zero_iff.mpr hsep)) (Finset.prod_ne_zero_iff.mpr fun j _ =>
      inv_ne_zero (Real.sqrt_pos.mpr (hs j)).ne')

/-- The coefficient vector is defined by the pairings of the chosen
packets with the modified test weights. -/
def coefficients (M : Mat n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := M⁻¹.mulVecLin

theorem continuous (M : Mat n) : Continuous (coefficients M) :=
  (continuous_const (y := M⁻¹)).matrix_mulVec continuous_id

theorem solve {M : Mat n} (h : M.det ≠ 0) (w : Fin n → ℝ) :
    M *ᵥ coefficients M w = w := by
  change M *ᵥ (M⁻¹ *ᵥ w) = w
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mulVec]

theorem inverse_continuous {A : Mat n} (h : A.det ≠ 0) :
    ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext x; exact Ring.inverse_eq_inv _]
  exact continuousAt_inv₀ h

/-- Perturbing the moment matrix is allowed uniformly over all target
coefficients. The bound includes the prescribed volume scaling. -/
theorem stable {A : Mat n} (h : A.det ≠ 0) (m : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ M in 𝓝 A, M.det ≠ 0 ∧ ∀ w : Fin n → ℝ,
      M *ᵥ coefficients M (m • w) = m • w ∧ ‖coefficients M (m • w)‖ ≤ D * ‖w‖ := by
  let rows (M : Mat n) : Fin n → Fin n → ℝ := fun i j => M i j
  have hc : Continuous rows := continuous_pi fun i => continuous_pi fun j =>
    continuous_id.matrix_elem i j
  have hd : ContinuousAt (fun M : Mat n => ‖rows M⁻¹‖) A :=
    (hc.continuousAt.comp (inverse_continuous h)).norm
  let L := ‖rows A⁻¹‖ + 1
  have hp : 0 < L := by unfold L; positivity
  have hb : ∀ᶠ M in 𝓝 A, ‖rows M⁻¹‖ < L :=
    hd.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨n * (L * ‖m‖),by positivity,?_⟩
  filter_upwards [(continuous_id.matrix_det.continuousAt (x := A)).eventually_ne h,hb] with M hm hv
  refine ⟨hm,fun w => ⟨solve hm _,?_⟩⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  change ‖∑ j, M⁻¹ i j * (m * w j)‖ ≤ _
  calc
    _ ≤ ∑ _ : Fin n, L * (‖m‖ * ‖w‖) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul]
      have hj : ‖M⁻¹ i j‖ ≤ L :=
        (norm_le_pi_norm (rows M⁻¹ i) j).trans ((norm_le_pi_norm (rows M⁻¹) i).trans hv.le)
      exact mul_le_mul hj (mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (norm_nonneg _))
        (by positivity) hp.le
    _ = _ := by simp; ring

end SingleControl.Ages
