module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Path
public import Mathlib.MeasureTheory.Function.Holder

/-! # The nonlocal term in (A.17) on real L² of the physical torus

The path acts on the entire real scalar space, including constants.
The norm-continuity proof uses the continuous dependence of the two
multipliers in the sup norm and Hölder's inequality with exponents ∞, 2.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusCurl
open scoped Topology ComplexConjugate ENNReal

variable {S : ℝ} {Y : ℝ → C(Torus, Plane)}
set_option maxHeartbeats 1500000

abbrev Scalar := Lp ℝ 2 haar

def firstSlot : Lp ℂ 2 haar →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 ![v,0]
      map_add' := by
        intro v w
        ext1 i
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rfl
        · exact (add_zero _).symm
      map_smul' := by
        intro c v
        ext1 i
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rfl
        · exact (smul_zero c).symm }
    1 (fun v => by
      change ‖(WithLp.toLp 2 ![v,0] : L2)‖ ≤ (1 : ℝ) * ‖v‖
      rw [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change ‖v‖ ^ 2 + ‖(0 : Lp ℂ 2 haar)‖ ^ 2 ≤ ‖v‖ ^ 2
      simp)

/-- Exact inclusion of real scalar data in the registry's first slot. -/
def encode : Scalar →L[ℝ] L2 := firstSlot.comp (Complex.ofRealCLM.compLpL 2 haar)

theorem encode_zero (w : Scalar) : ∀ᵐ q ∂haar, encode w 0 q = (w q : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp w

theorem encode_one (w : Scalar) : encode w 1 = 0 := rfl

theorem encode_real (w : Scalar) : IsReal (encode w) := by
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · filter_upwards [encode_zero w] with q h
    rw [h,Complex.conj_ofReal]
  · rw [encode_one]
    simp

/-- The real velocity component reconstructed by (A.13). -/
def componentK (i : Fin 2) : Scalar →L[ℝ] Scalar :=
  (Complex.reCLM.compLpL 2 haar).comp
    ((PiLp.proj 2 (fun _ : Fin 2 => Lp ℂ 2 haar) i).comp (K.comp encode))

theorem componentK_ae (i : Fin 2) (w : Scalar) :
    ∀ᵐ q ∂haar, componentK i w q = (K (encode w) i q).re :=
  Complex.reCLM.coeFn_compLp (K (encode w) i)

def product : C(Torus, ℝ) →L[ℝ] Scalar →L[ℝ] Scalar :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL haar ∞ 2 2).comp
    (ContinuousMap.toLp ∞ haar ℝ)

theorem product_ae (f : C(Torus, ℝ)) (v : Scalar) :
    ∀ᵐ q ∂haar, product f v q = f q * v q := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (f.toLp ∞ haar ℝ) v,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) haar f] with q hq hf
  exact hq.trans (by rw [hf]; rfl)

/-- Operator-norm continuity, including at the two endpoints. -/
def operator (h : SmoothPath S Y) : C(Time S, Scalar →L[ℝ] Scalar) where
  toFun t := (product (coefficient h 0 t)).comp (componentK 0) +
    (product (coefficient h 1 t)).comp (componentK 1)
  continuous_toFun :=
    ((product.continuous.comp (coefficient h 0).continuous).clm_comp continuous_const).add
      ((product.continuous.comp (coefficient h 1).continuous).clm_comp continuous_const)

/-- The positive-sign perturbation N in the Euler equation. The
Volterra correction in Kernel.correction supplies the minus sign. -/
def perturbation (h : SmoothPath S Y) : Perturbation S Scalar where
  op := operator h
  strong := ((operator h).continuous.comp continuous_fst).clm_apply continuous_snd
  bound := ‖operator h‖
  nonneg := norm_nonneg (operator h)
  estimate r := (operator h).norm_coe_le_norm r

theorem perturbation_ae (h : SmoothPath S Y) (t : Time S) (w : Scalar) :
    ∀ᵐ q ∂haar, (perturbation h).op t w q =
      ∑ i : Fin 2, (K (encode w) i q).re * curlGradient Y t i q := by
  have hp (i : Fin 2) : ∀ᵐ q ∂haar, product (coefficient h i t) (componentK i w) q =
      (K (encode w) i q).re * curlGradient Y t i q := by
    filter_upwards [product_ae (coefficient h i t) (componentK i w),
      componentK_ae i w] with q hq hk
    rw [hq, hk, mul_comm]
    rfl
  filter_upwards [hp 0, hp 1, Lp.coeFn_add (product (coefficient h 0 t) (componentK 0 w))
    (product (coefficient h 1 t) (componentK 1 w))] with q h₀ h₁ ha
  rw [Fin.sum_univ_two, ← h₀, ← h₁]
  exact ha

/-- The area factor converting Haar L² to ordinary L² is the same on
both sides of the bound. -/
theorem bounded_nonlocal (h : SmoothPath S Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Time S) (w : Scalar),
      period * ‖(perturbation h).op t w‖ ≤ C * (period * ‖w‖) := by
  refine ⟨(perturbation h).bound, (perturbation h).nonneg, fun t w => ?_⟩
  rw [mul_left_comm (perturbation h).bound]
  exact mul_le_mul_of_nonneg_left (((perturbation h).op t).le_opNorm w |>.trans
    (mul_le_mul_of_nonneg_right ((perturbation h).estimate t) (norm_nonneg _))) period_pos.le

theorem continuous_nonlocal (h : SmoothPath S Y) :
    Continuous (fun p : Time S × Scalar => (perturbation h).op p.1 p.2) :=
  (perturbation h).strong

end Planar.Linearised.Periodic
