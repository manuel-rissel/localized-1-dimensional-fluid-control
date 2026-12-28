module
public import SingleControl.Theorems.SmoothingDifference
import Mathlib.Tactic.Positivity

/-! # Dissipation in the difference of two vorticity equations -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.IntegratedCurl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν K T s a b t E R C : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
  {u : EnergyVelocity Ω ν T x F} {v : EnergyVelocity Ω ν T y G}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

private theorem young (hν : 0 < ν) (D A : H Ω) :
    2 * ⟪D,A⟫_ℝ ≤ ν * ‖D‖^2 + ν⁻¹ * ‖A‖^2 := by
  have h := mul_le_mul_of_nonneg_left (real_inner_le_norm D A) (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc] at h
  exact h.trans (two_mul_le_add_mul_sq hν)

/-- Each of the two forcing terms consumes only half of the viscosity.
The remaining viscosity controls the gradient of the curl difference. -/
theorem flux_power (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (w v : X Ω) (D A f g : H Ω)
    (hw : DirichletGraph (curl Ω w) D) (hv : DirichletGraph (curl Ω v) A) :
    2 * ⟪D-A,curlFlux ν w D f - curlFlux ν v A g⟫_ℝ + ν * ‖D-A‖^2 ≤
    LocalizedBoundary.curlConstant Ω K (ν/2) *
      (‖f-g‖^2 + ‖val Ω (w-v)‖ * ‖w-v‖ * (scalarFour (curl Ω v))^2) := by
  have he : curlFlux ν w D f - curlFlux ν v A g =
      advect w (curl Ω w - curl Ω v) + advect (w-v) (curl Ω v) -
        ν • (D-A) + turnField Ω (f-g) := by
    rw [← advect_sub l w v hw hv,smul_sub,map_sub,curlFlux,curlFlux]
    abel
  rw [he,inner_add_right,inner_sub_right,inner_add_right,dom.advect_cancel w (hw.sub hv),
    real_inner_smul_right,real_inner_self_eq_norm_sq,pairing_turnField]
  have hp := half_pos hν
  refine le_trans (b := (ν/2)⁻¹ * (‖f-g‖^2 + ‖advect (w-v) (curl Ω v)‖^2)) ?_ ?_
  · linarith only [young hp (D-A) (advect (w-v) (curl Ω v)),
      force_pair_bound hp (f-g) (D-A)]
  rw [LocalizedBoundary.curlConstant,abs_of_pos (inv_pos.mpr hp),
    mul_assoc (ν/2)⁻¹,mul_add (max _ _)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
  apply add_le_add (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
  refine (advect_sq l (w-v) hv).trans ?_
  rw [mul_assoc (K * ‖curl Ω‖),mul_assoc (K * ‖curl Ω‖)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Integration of a power inequality on each initial subinterval. -/
theorem integrated_power {z : ℝ → Scalar Ω} {D A : ℝ → H Ω} {P : ℝ → ℝ}
    (hw : WeakFlux T z A) (hz : ContinuousOn z (Icc 0 T))
    (ha : MemLp A 2 τ) (hd : MemLp D 2 τ)
    (hg : ∀ᵐ r ∂τ, DirichletGraph (z r) (D r)) (hi : Integrable P τ)
    (hn : ∀ r, 0 ≤ P r)
    (hp : ∀ᵐ r ∂τ, 2 * ⟪D r,A r⟫_ℝ + ν * ‖D r‖^2 ≤ P r)
    (ht : t ∈ Icc 0 T) :
    ‖z t‖^2 + ν * cost D 0 t ≤ ‖z 0‖^2 + ∫ r in Icc 0 T, P r := by
  have hs : Ioc (0:ℝ) t ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hμ := Measure.restrict_mono_set volume hs
  have h₁ : Integrable (fun r => ⟪D r,A r⟫_ℝ) τ :=
    (hd.norm.integrable_mul ha.norm).mono' (hd.aestronglyMeasurable.inner ha.aestronglyMeasurable)
      (Eventually.of_forall fun r => norm_inner_le_norm _ _)
  have h₂ : Integrable (fun r => ‖D r‖^2) τ := hd.integrable_norm_pow (by norm_num)
  have hb := (integral_mono_ae (((h₁.const_mul 2).add (h₂.const_mul ν)).mono_measure hμ)
    (hi.mono_measure hμ) (ae_restrict_of_ae_restrict_of_subset hs hp)).trans
    (integral_mono_measure hμ (Eventually.of_forall hn) hi)
  rw [integral_add' ((h₁.const_mul 2).mono_measure hμ) ((h₂.const_mul ν).mono_measure hμ),
    integral_const_mul,integral_const_mul] at hb
  have he := hw.chain hz ha hd hg ht
  rw [intervalIntegral.integral_of_le ht.1] at he
  rw [cost_eq ht.1,intervalIntegral.integral_of_le ht.1]
  linarith only [hb,he]

/-- The forcing cost and mixed term over the full interval control every
partial enstrophy balance. The gradients are the actual Dirichlet gradients. -/
theorem evolution (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (hf : MemLp F 2 τ) (hg : MemLp G 2 τ)
    (p : CurlPath u) (q : CurlPath v) (ht : t ∈ Icc 0 T) :
    ‖p.z t-q.z t‖^2 + ν * cost (p.G-q.G) 0 t ≤ ‖p.z 0-q.z 0‖^2 +
      LocalizedBoundary.curlConstant Ω K (ν/2) * (cost (F-G) 0 T +
        ∫ r in Icc 0 T, Free.mixed (u.w-v.w) (fun r => (scalarFour (q.z r))^2) r) := by
  let A := LocalizedBoundary.curlConstant Ω K (ν/2)
  let P := Free.mixed (u.w-v.w) (fun r => (scalarFour (q.z r))^2)
  have hd : ∀ᵐ r ∂τ, DirichletGraph ((p.z-q.z) r) ((p.G-q.G) r) := by
    filter_upwards [p.gradient,q.gradient] with r hr hr' using hr.sub hr'
  have hi : Integrable (fun r => ‖(F-G) r‖^2) τ := (hf.sub hg).integrable_norm_pow (by norm_num)
  have hj : Integrable P τ := q.mixed_integrable u
  have hb : Integrable (fun r => A * (‖(F-G) r‖^2 + P r)) τ := (hi.add hj).const_mul A
  have hn (r : ℝ) : 0 ≤ A * (‖(F-G) r‖^2 + P r) := by
    apply mul_nonneg (curlConstant_nonneg _ _ _)
    unfold P Free.mixed
    positivity
  refine (integrated_power (ν := ν) (p.equation.sub q.equation p.flux q.flux)
    (p.continuous.sub q.continuous) (p.flux.sub q.flux) (p.dissipation.sub q.dissipation)
    hd hb hn ?_ ht).trans_eq ?_
  · filter_upwards [p.gradient,q.gradient,p.agrees,q.agrees] with r hp hq hu hv
    rw [hu] at hp
    rw [hv] at hq
    simp only [P,Free.mixed,Pi.sub_apply,hv]
    exact flux_power dom l hν (u.w r) (v.w r) (p.G r) (q.G r) (F r) (G r) hp hq
  · rw [integral_const_mul,integral_add hi hj,cost,← integral_Icc_eq_integral_Ioo]
    rfl

end SingleControl.Theorems.IntegratedCurl
