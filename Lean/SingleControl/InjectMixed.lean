module
public import SingleControl.InjectHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mixed temporal and spatial norms of a heat solution -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

structure Mixed (S B : ℝ) (z : ℝ → Scalar Ω) : Prop where
  measurable : AEStronglyMeasurable z (volume.restrict (Icc 0 S))
  fourth : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), MemLp (⇑(z t)) 4 (volume.restrict Ω)
  integrable : Integrable (fun t => scalarFour (z t)^2) (volume.restrict (Icc 0 S))
  bound : (∫ t in Icc (0:ℝ) S, scalarFour (z t)^2) ≤ B

theorem heat_control (p : HeatPath 1 S x J) (hj : MemLp J 2 τ) (hS : 0 < S)
    (he : ‖x‖^2 + work S J ≤ M) :
    (∀ t ∈ Icc 0 S, ‖p.z t‖^2 ≤ M) ∧ work S p.G ≤ M := by
  constructor
  · intro t ht
    exact (le_add_of_nonneg_right (work_nonneg t p.G)).trans ((heat_energy p hj ht).trans he)
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      ((heat_energy p hj (right_mem_Icc.mpr hS.le)).trans he)

theorem heat_mixed (p : HeatPath 1 S x J) (hj : MemLp J 2 τ) (hS : 0 < S)
    (he : ‖x‖^2 + work S J ≤ M) :
    Mixed S (ladyConstant * Real.sqrt S * M) p.z := by
  obtain ⟨hv,hg⟩ := heat_control p hj hS he
  have hm := (work_nonneg _ _).trans hg
  have hl := ladyConstant_nonneg
  have hs := Real.sqrt_pos.mpr hS
  have hz : AEStronglyMeasurable p.z τ := p.continuous.aestronglyMeasurable measurableSet_Icc
  have h₀ : ∀ᵐ t ∂τ, ‖p.z t‖^2 ≤ M :=
    ae_restrict_of_forall_mem measurableSet_Icc hv
  have hi : Integrable (fun t => scalarFour (p.z t)^2) τ :=
    (scalar_four_memLp hz p.dissipation p.gradient h₀).integrable (by norm_num)
  refine ⟨hz,p.gradient.mono (fun _ ht => ht.memLp),hi,?_⟩
  have hd := p.dissipation.integrable_norm_pow (p := 2) (by norm_num)
  have hc : Integrable (fun _ : ℝ => M) τ := integrable_const _
  have h := integral_mono_ae (hi.const_mul (2*Real.sqrt S))
    ((hc.add (hd.const_mul S)).const_mul ladyConstant) (by
      filter_upwards [p.gradient,h₀] with t ht hb
      change 2*Real.sqrt S * scalarFour (p.z t)^2 ≤ ladyConstant * (M + S*‖p.G t‖^2)
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      have h₁ := ht.lady.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (sq_nonneg _))
      rw [mul_pow,mul_pow,Real.sq_sqrt hS.le,← pow_mul,show (2:ℕ)*2 = 4 by rfl]
      nlinarith only [mul_le_mul_of_nonneg_left h₁ hS.le,
        sq_nonneg (ladyConstant*(M - S*‖p.G t‖^2))])
  rw [integral_const_mul,integral_const_mul,integral_add' hc (hd.const_mul _),
    setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hS.le,smul_eq_mul,integral_const_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt S by positivity)
  refine h.trans ?_
  have h' := mul_le_mul_of_nonneg_left hg (mul_nonneg hl hS.le)
  unfold work at h'
  rw [show 2 * Real.sqrt S * (ladyConstant * Real.sqrt S * M) =
      2*ladyConstant * (Real.sqrt S)^2*M by ring, Real.sq_sqrt hS.le]
  linarith only [h']

end SingleControl.Injection
