module

public import Boundary.ForcedDifference
public import Boundary.AdvectiveBound
public import Boundary.FastFlux
public import Boundary.FeedbackSolve

/-! # Weak scalar energy and stability with a variable coefficient -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω
variable {z y : ℝ → Scalar Ω} {W V A B : ℝ → H Ω} {f a : ℝ → ℝ}
  {z₀ y₀ : Scalar Ω} {M R K C : ℝ}

/-- The Dirichlet remainder, its spatial gradient and the flux paired
with test gradients. The flux includes diffusion and the applied load. -/
structure FluxPath (T : ℝ) (z : ℝ → Scalar Ω) (W A : ℝ → H Ω) : Prop where
  continuous : ContinuousOn z (Icc 0 T)
  gradient : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), DirichletGraph (z t) (W t)
  dissipation : MemLp W 2 (volume.restrict (Icc (0:ℝ) T))
  flux : MemLp A 2 (volume.restrict (Icc (0:ℝ) T))
  equation : WeakFlux T z A

theorem FluxPath.sub (p : FluxPath T z W A) (q : FluxPath T y V B) :
    FluxPath T (z-y) (W-V) (A-B) := by
  refine ⟨p.continuous.sub q.continuous,?_,p.dissipation.sub q.dissipation,
    p.flux.sub q.flux,p.equation.sub q.equation p.flux q.flux⟩
  filter_upwards [p.gradient,q.gradient] with t hp hq using hp.sub hq

theorem FluxPath.four (p : FluxPath T z W A) :
    MemLp (fun t => scalarFour (z t) ^ 2) 2 τ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous
  apply scalar_four_memLp (B := M^2) (p.continuous.aestronglyMeasurable measurableSet_Icc)
    p.dissipation p.gradient
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2

/-- Energy identity (A.7) before replacing the flux by its equation. -/
theorem FluxPath.energy (p : FluxPath T z W A) (ht : t ∈ Icc 0 T) :
    ‖z t‖^2 - ‖z 0‖^2 = 2 * (∫ r in (0:ℝ)..t, ⟪W r,A r⟫_ℝ) :=
  p.equation.chain p.continuous p.flux p.dissipation p.gradient ht

/-- An L² stability bound retaining the space-time gradient norm. -/
theorem FluxPath.estimate (p : FluxPath T z W A) (hν : 0 < ν)
    (ha : IntegrableOn a (Icc 0 T)) (h₁ : ∀ r, 0 ≤ a r)
    (hf : IntegrableOn f (Icc 0 T)) (h₂ : ∀ r, 0 ≤ f r)
    (hb : ∀ᵐ r ∂τ, 2 * ⟪W r,A r⟫_ℝ + ν * ‖W r‖^2 ≤ f r + a r * ‖z r‖^2)
    (ht : t ∈ Icc 0 T) :
    ‖z t‖^2 + ν * (∫ r in (0:ℝ)..t, ‖W r‖^2) ≤
      Real.exp (∫ r in (0:ℝ)..T, a r) * (‖z 0‖^2 + ∫ r in (0:ℝ)..T, f r) := by
  have hT := ht.1.trans ht.2
  let q (t : ℝ) := ‖z t‖^2 + ν * (∫ r in (0:ℝ)..t, ‖W r‖^2)
  have hi : IntegrableOn (fun t => ⟪W t,A t⟫_ℝ) (Icc 0 T) := by
    refine (p.dissipation.norm.integrable_mul p.flux.norm).mono'
      (p.dissipation.aestronglyMeasurable.inner p.flux.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun _ => norm_inner_le_norm _ _
  have hd : IntegrableOn (fun t => ‖W t‖^2) (Icc 0 T) :=
    p.dissipation.integrable_norm_pow (by norm_num)
  have hq : ContinuousOn q (Icc 0 T) := by
    have hc : ContinuousOn (fun t => ∫ r in (0:ℝ)..t, ‖W r‖^2) (Icc 0 T) := by
      rw [← uIcc_of_le hT] at hd ⊢
      exact intervalIntegral.continuousOn_primitive_interval hd
    exact (p.continuous.norm.pow 2).add (continuousOn_const.mul hc)
  refine le_trans (forced_comparison (ν := ν) (c := ‖z 0‖^2)
    hq ha h₁ hi hd hf h₂ ?_ ?_ t ht) ?_
  · intro r hr
    exact congrArg (· + ν * ∫ s in (0:ℝ)..r, ‖W s‖^2)
      (sub_eq_iff_eq_add'.mp (p.energy hr))
  · filter_upwards [hb,ae_restrict_mem measurableSet_Icc] with r hr ht'
    exact hr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hν.le (intervalIntegral.integral_nonneg ht'.1 (fun _ _ => sq_nonneg _)))) (h₁ r)))
  · have ha' := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ha
    have hf' := intervalIntegral.integral_nonneg (μ := volume) hT (fun r _ => h₂ r)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall h₁) ha'))
      (add_nonneg (sq_nonneg _) hf')

theorem young (hν : 0 < ν) (G H : LocalizedBoundary.Spatial.H Ω) :
    2 * ⟪G,H⟫_ℝ ≤ ν * ‖G‖^2 + ν⁻¹ * ‖H‖^2 := by
  apply le_of_mul_le_mul_left _ hν
  rw [mul_add,← mul_assoc ν ν⁻¹,mul_inv_cancel₀ hν.ne']
  have h := sq_nonneg ‖ν • G - H‖
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hν.le,real_inner_smul_left] at h
  linarith only [h]

end Planar.FreeControl
