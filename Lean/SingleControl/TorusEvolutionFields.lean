module
public import Planar.Extras.TorusData
public import Planar.PeriodicData.Endpoint
public import ControlFoundations.Momentum
import Mathlib.Tactic.Ring

/-! # Physical scaling identities on the torus -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

open scoped ComplexConjugate

theorem component_mul (a : ℝ) (u : L2) (i : Fin 2) :
    ∀ᵐ q ∂haar, (a • u) i q = (a : ℂ) * u i q := by
  filter_upwards [Lp.coeFn_smul a (u i)] with q h
  exact h.trans (Complex.real_smul)

theorem real_mul (a : ℝ) {u : L2} (hu : IsReal u) : IsReal (a • u) := by
  intro i
  filter_upwards [hu i,component_mul a u i] with q h h'
  rw [h',map_mul,Complex.conj_ofReal,h]

theorem average_mul (a : ℝ) (u : L2) (i : Fin 2) (v : Torus → ℂ) :
    (∫ q, v q * (a • u) i q ∂haar) = a * ∫ q, v q * u i q ∂haar := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [component_mul a u i] with q h
  rw [h]; ring

theorem velocity_mul (a : ℝ) {u : L2} (hu : Velocity u) : Velocity (a • u) := by
  refine ⟨real_mul a hu.1,fun φ hφ => ?_⟩
  simp_rw [average_mul,← Finset.mul_sum,hu.2 φ hφ,mul_zero]

theorem diffusion_mul (a : ℝ) (u : L2) (φ : C(Torus, Plane)) :
    diffusion (a • u) φ = a * diffusion u φ := by
  unfold diffusion
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [component_mul a u i] with q h
  rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]

theorem transport_mul (a : ℝ) (u : L2) (φ : C(Torus, Plane)) :
    transport (a • u) φ = a^2 * transport u φ := by
  unfold transport
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [component_mul a u i,component_mul a u j] with q h k
  rw [h,k,Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem tested_mul (a : ℝ) (u f : L2) (φ : C(Torus, Plane)) :
    testedRHS a (a • u) (a^2 • f) φ = a^2 * testedRHS 1 u f φ := by
  rw [testedRHS,testedRHS,diffusion_mul,transport_mul,Momentum.pairing_smul_left]
  ring

theorem power_mul (a : ℝ) (u f : L2) :
    pairing (a^2 • f) (a • u) = a^3 * pairing f u := by
  have h (v w : L2) : pairing v w = pairing w v := by
    unfold pairing
    exact inner_re_symm (𝕜 := ℂ) v w
  rw [Momentum.pairing_smul_left,h f,Momentum.pairing_smul_left,h u]
  ring

theorem dissipation_mul (a : ℝ) (u : L2) :
    dissipation (a • u) = a^2 * dissipation u := by
  have he (k : ℤ × ℤ) (i : Fin 2) : ‖coeff (a • u) k i‖ ^ 2 = a^2 * ‖coeff u k i‖ ^ 2 := by
    unfold coeff
    rw [average_mul,norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold dissipation
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp_rw [he,← Finset.mul_sum]
  ring

theorem hs_mul (a : ℝ) {u : L2} (h : MemHs j u) :
    MemHs j (a • u) ∧ hsNorm j (a • u) = |a| * hsNorm j u := by
  obtain ⟨z,rfl⟩ := (SobolevNorm.memHs_iff j u).mp h
  refine ⟨SobolevNorm.memHs j (a • z),?_⟩
  change hsNorm j (a • z).val = _
  rw [ForceBochner.norm_eq,ForceBochner.norm_eq,norm_smul,Real.norm_eq_abs]
  ring

end SingleControl.TorusEvolution
