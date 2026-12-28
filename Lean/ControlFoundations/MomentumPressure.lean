module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PressureTestBounds
public import ControlFoundations.ForcedMean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Recovering the pressure in the physical Navier–Stokes equation

We work in unit coordinates for a scalar test q, so that its physical
value at x is q(x / (2π)). The choice of amplitude in the vector change
of period makes the scalar test paired with p exactly div φ.

Write K for the zero-mean Biot–Savart operator and J for a quarter turn.
Then div(JKq) = mean(q) - q. The field JKq has zero curl and zero mean,
so the velocity is orthogonal to it. Testing the unprojected right hand
side on JKq gives the normalized pressure. On a general vector test φ
the integrated law acquires the term +⟨p, div φ⟩ on the right.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.MomentumPressure

open Set MeasureTheory FlowAnalysis Registry
open RealSmoothSobolev (SmoothField smooth periodic realize)
open AdjointScalar (scalars curl velocity)
open DistributionCancel (rotate curl_rotate rotate_rotate)
open DistributionScalarGroup (constant velocity_constant)
open PhysicalMeanZeroDensity (lerayField correctedField realize_lerayField)
open DistributionAction (OrderAtMost sobolev_bound)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

def unitTest (φ : C(Torus, Plane)) (hφ : IsSmooth φ) : SmoothField :=
  scale.symm (WeakTest.spatial φ hφ)

theorem physical_unitTest (φ : C(Torus, Plane)) (hφ : IsSmooth φ) :
    physical (unitTest φ hφ) = φ := by
  rw [physical,unitTest,LinearEquiv.apply_symm_apply,WeakTest.quotient_spatial]

/-- The scalar test on the unit cell corresponding to physical divergence. -/
def divTest (φ : C(Torus, Plane)) (hφ : IsSmooth φ) : scalars :=
  curl (rotate (unitTest φ hφ))

theorem divTest_apply (φ : C(Torus, Plane)) (hφ : IsSmooth φ) (x : Plane) :
    (divTest φ hφ : Plane → ℝ) (period⁻¹ • x) = divergence (lift φ) x := by
  rw [divTest,curl_rotate,← PeriodDifferential.divergence_rescale period_pos,
    unitTest,LinearEquiv.apply_symm_apply]
  rfl

/-- The pressure term uses the distributional gradient already defined
on arbitrary smooth vector tests in the adjoint calculation. -/
theorem gradient_divTest (p : scalars →ₗ[ℝ] ℝ) (φ : C(Torus, Plane)) (hφ : IsSmooth φ) :
    DistributionCancel.gradient p (unitTest φ hφ) = -p (divTest φ hφ) :=
  DistributionCancel.gradient_apply p _

/-- A lift of minus the mean-free part of a scalar to a pure potential field. -/
def potential : scalars →ₗ[ℝ] SmoothField := rotate.comp velocity

theorem potential_div (q : scalars) (x : Plane) :
    PhysicalStress.divergence (potential q) x =
      AdjointScalar.mean q - (q : Plane → ℝ) x := by
  rw [← curl_rotate,potential,LinearMap.comp_apply,rotate_rotate,map_neg]
  change -((curl (velocity q) : Plane → ℝ) x) = _
  rw [AdjointScalar.curl_velocity,neg_sub]

theorem potential_leray (q : scalars) : lerayField (potential q) = 0 := by
  have hm : PhysicalMean.physicalMean (potential q) = 0 := by
    rw [potential,LinearMap.comp_apply,DistributionCancel.mean_rotate,AdjointScalar.velocity_mean]
    exact map_zero LinearizedProjectionBounds.quarterTurnCLM
  have hc : curl (potential q) = 0 := by
    apply Subtype.ext
    funext x
    exact (curl_rotate (velocity q) x).trans (AdjointScalar.velocity_div q x)
  have h := AdjointScalar.velocity_curl (potential q)
  rw [hc,map_zero,correctedField,hm,map_zero,sub_zero] at h
  exact h.symm

/-- The orthogonality is in the actual L² space of the statement. -/
theorem potential_project (q : scalars) :
    ForceProjection.project (toL2 (physical (potential q))) = 0 := by
  have hz : TorusFourier.leray (realize 0 (potential q)).val = 0 := by
    rw [← TorusSobolev.projection_underlying,← realize_lerayField,potential_leray,map_zero]
    rfl
  apply (PeriodL2.pullback period_pos).injective
  erw [map_zero (PeriodL2.pullback period_pos)]
  rw [ForceProjection.pullback_project,toL2_physical,
    PeriodL2.pullback_smooth period_pos _ 0,PeriodFourier.realize_rescale]
  change TorusFourier.leray (period • (realize 0 (potential q)).val) = 0
  rw [TorusFourier.leray.map_smul_of_tower, hz, smul_zero]

theorem potential_pairing {v : L2} (hv : IsWeaklySolenoidal v) (q : scalars) :
    pairing v (toL2 (physical (potential q))) = 0 := by
  have h := ForceProjection.pairing_project (toL2 (physical (potential q))) v hv
  rw [potential_project,pairing,inner_zero_left,Complex.zero_re] at h
  rw [pairing,PhysicalEnergyEvolution.real_inner_symm]
  exact h.symm

def solenoidalTest (φ : C(Torus, Plane)) (hφ : IsSmooth φ) : C(Torus, Plane) :=
  physical (unitTest φ hφ + potential (divTest φ hφ))

theorem solenoidalTest_div (φ : C(Torus, Plane)) (hφ : IsSmooth φ) (x : Plane) :
    divergence (lift (solenoidalTest φ hφ)) x = 0 := by
  let F := unitTest φ hφ
  let q := curl (rotate F)
  have he : curl (rotate (F + potential q)) = 0 := by
    rw [map_add,map_add]
    apply Subtype.ext
    funext y
    change (q : Plane → ℝ) y + (curl (rotate (potential q)) : Plane → ℝ) y = 0
    rw [curl_rotate (potential q),potential_div,show AdjointScalar.mean q = 0 from
      AdjointScalar.mean_curl _,zero_sub,add_neg_cancel]
  rw [solenoidalTest,lift_physical]
  change PhysicalStress.divergence (scale (F + potential q)) x = 0
  rw [PeriodDifferential.divergence_rescale,← curl_rotate,he]
  rfl

theorem pair_solenoidalTest {v : L2} (hv : IsWeaklySolenoidal v)
    (φ : C(Torus, Plane)) (hφ : IsSmooth φ) :
    pairing v (toL2 (solenoidalTest φ hφ)) = pairing v (toL2 φ) := by
  unfold solenoidalTest
  have h := (pairing_estimate v).add (unitTest φ hφ) (potential (divTest φ hφ))
  rw [physical_unitTest,potential_pairing hv,add_zero] at h
  exact h

def testedLinear (ν : ℝ) (u h : L2) : SmoothField →ₗ[ℝ] ℝ where
  toFun F := testedRHS ν u h (physical F)
  map_add' := (tested_estimate ν u h).add
  map_smul' := (tested_estimate ν u h).smul

/-- Reconstructed pressure at a single time. -/
def pressure (ν : ℝ) (u h : L2) : scalars →ₗ[ℝ] ℝ :=
  (testedLinear ν u h).comp potential

theorem pressure_apply (ν : ℝ) (u h : L2) (q : scalars) :
    pressure ν u h q = testedRHS ν u h (physical (potential q)) := rfl

theorem pressure_normalized (ν : ℝ) (u h : L2) (a : ℝ) :
    pressure ν u h (constant a) = 0 := by
  rw [pressure,LinearMap.comp_apply,potential,LinearMap.comp_apply,velocity_constant,
    map_zero,map_zero]

theorem pressure_order (ν : ℝ) (u h : L2) : OrderAtMost 3 (pressure ν u h) := by
  obtain ⟨C,hC,k⟩ := (tested_estimate ν u h).bound
  refine ⟨C * (2 * Real.sqrt (6 * 3 ^ (3:ℕ) * (((3:ℕ):ℝ)+1))),by positivity,?_⟩
  intro q M hM hq
  rw [mul_assoc,mul_assoc]
  apply (k (velocity q)).trans
  exact mul_le_mul_of_nonneg_left ((AdjointScalar.velocity_bound 3 q).trans
    (mul_le_mul_of_nonneg_left (sobolev_bound 3 q M hM hq) (by norm_num))) hC

theorem tested_solenoidalTest (ν : ℝ) (u h : L2) (φ : C(Torus, Plane)) (hφ : IsSmooth φ) :
    testedRHS ν u h (solenoidalTest φ hφ) =
      testedRHS ν u h φ + pressure ν u h (divTest φ hφ) := by
  have k := (tested_estimate ν u h).add (unitTest φ hφ) (potential (divTest φ hφ))
  rw [physical_unitTest] at k
  exact k

/-- The unprojected integrated equation. Every smooth periodic vector field
is allowed, and the pressure acts on the true divergence by divTest_apply. -/
structure FullMomentum (ν T : ℝ) (u h : ℝ → L2) (p : ℝ → scalars →ₗ[ℝ] ℝ) : Prop where
  order : ∀ t, OrderAtMost 3 (p t)
  normalized : ∀ t a, p t (constant a) = 0
  integrable : ∀ q, IntegrableOn (fun t => p t q) (Icc 0 T)
  momentum : ∀ φ : C(Torus, Plane), ∀ hφ : IsSmooth φ,
    IntegrableOn (fun t => testedRHS ν (u t) (h t) φ + p t (divTest φ hφ)) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, pairing (u t) (toL2 φ) = pairing (u 0) (toL2 φ) +
      ∫ s in (0:ℝ)..t, testedRHS ν (u s) (h s) φ + p s (divTest φ hφ)

variable {ν T : ℝ} {u₀ : L2} {u h : ℝ → L2}

theorem pressure_integrable (hu : Solution ν T u₀ h u) (hh : IntegrableOn h (Icc 0 T))
    (q : scalars) : IntegrableOn (fun t => pressure ν (u t) (h t) q) (Icc 0 T) := by
  let φ := physical (potential q)
  have hφ : IsSmooth φ := smooth_physical _
  have hf : IntegrableOn (fun t => pairing (h t) (toL2 φ)) (Icc 0 T) := by
    simpa only [Momentum.observation_apply,IntegrableOn] using
      (Momentum.observation (toL2 φ)).integrable_comp hh
  have hv : Continuous (fun w => ν * diffusion w φ) :=
    continuous_const.mul (WeakLimit.continuous_diffusion φ hφ)
  have hd : IntegrableOn (fun t => ν * diffusion (u t) φ) (Icc 0 T) :=
    (hv.comp_continuousOn hu.continuous).integrableOn_Icc
  have ht : IntegrableOn (fun t => transport (u t) φ) (Icc 0 T) :=
    ((WeakLimit.continuous_transport φ hφ).comp_continuousOn hu.continuous).integrableOn_Icc
  exact (hf.sub hd).add ht

theorem full (hu : Solution ν T u₀ h u) (hh : IntegrableOn h (Icc 0 T)) :
    FullMomentum ν T u h (fun t => pressure ν (u t) (h t)) := by
  refine ⟨fun _ => pressure_order _ _ _,fun _ => pressure_normalized _ _ _,
    pressure_integrable hu hh,?_⟩
  intro φ hφ
  obtain ⟨hi,he⟩ := hu.momentum (solenoidalTest φ hφ) (smooth_physical _)
    (solenoidalTest_div φ hφ)
  simp only [tested_solenoidalTest] at hi he
  refine ⟨hi,fun t ht => ?_⟩
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have k := he t ht
  rw [pair_solenoidalTest (hu.solenoidal t ht).2,
    pair_solenoidalTest (hu.solenoidal 0 h0).2] at k
  exact k

theorem reconstruct (hu : Solution ν T u₀ h u) (hh : IntegrableOn h (Icc 0 T)) :
    ∃ p, FullMomentum ν T u h p := ⟨_, full hu hh⟩

theorem reconstruct_total {r : ℕ} {f : ℝ → L2}
    {g : Fin 2 → C(Torus,Plane)} {c : Fin 2 → ℝ → ℝ}
    (hu : Solution ν T u₀ (totalForce f g c) u) (hf : PrescribedForce r T f)
    (hc : Admissible T c) : ∃ p, FullMomentum ν T u (totalForce f g c) p := by
  apply reconstruct hu
  have hcont : Continuous (forcing g c) := by
    unfold forcing
    exact continuous_finsetSum _ fun i _ => (hc i).1.continuous.smul continuous_const
  exact (ForcedMean.integrable_force hf.1).add hcont.continuousOn.integrableOn_Icc

namespace FullMomentum

variable {p p' : ℝ → scalars →ₗ[ℝ] ℝ}

/-- Every scalar velocity observation has an absolutely continuous representative
given by its actual values, including at the two endpoints. -/
theorem absolutelyContinuous (hp : FullMomentum ν T u h p) (hT : 0 ≤ T)
    (φ : C(Torus,Plane)) (hφ : IsSmooth φ) :
    AbsolutelyContinuousOnInterval (fun t => pairing (u t) (toL2 φ)) 0 T := by
  obtain ⟨hi,he⟩ := hp.momentum φ hφ
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi
  have h₁ := hI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have h₀ : AbsolutelyContinuousOnInterval (fun _ => pairing (u 0) (toL2 φ)) 0 T :=
    contDiffOn_const.absolutelyContinuousOnInterval
  apply (h₀.add h₁).congr
  rw [uIcc_of_le hT]
  exact fun t ht => (he t ht).symm

/-- The differential equation for each individual smooth test holds a.e.
The exceptional set may depend on the test. -/
theorem ae_equation (hp : FullMomentum ν T u h p) (hT : 0 ≤ T)
    (φ : C(Torus,Plane)) (hφ : IsSmooth φ) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → HasDerivAt (fun r => pairing (u r) (toL2 φ))
      (testedRHS ν (u t) (h t) φ + p t (divTest φ hφ)) t := by
  obtain ⟨hi,he⟩ := hp.momentum φ hφ
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi
  have hd := hI.ae_hasDerivAt_integral
  rw [uIcc_of_le hT] at hd
  have hi' : Ioo 0 T =ᵐ[volume] Icc 0 T := Ioo_ae_eq_Icc
  filter_upwards [hd,hi'] with t ht heq hmem
  have hto : t ∈ Ioo 0 T := heq.symm ▸ hmem
  apply ((ht hmem 0 ⟨le_rfl,hT⟩).const_add (pairing (u 0) (toL2 φ))).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hto.1 hto.2] with r hr
  exact he r hr

/-- Space-time testing with arbitrary smooth spatial vector fields and
C¹ time factors. The endpoint terms retain both velocity traces. -/
theorem spacetime (hp : FullMomentum ν T u h p) (hT : 0 ≤ T)
    (φ : C(Torus,Plane)) (hφ : IsSmooth φ) (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) :
    (∫ t in (0:ℝ)..T, pairing (u t) (toL2 φ) * deriv θ t) =
      pairing (u T) (toL2 φ) * θ T - pairing (u 0) (toL2 φ) * θ 0 -
      ∫ t in (0:ℝ)..T, (testedRHS ν (u t) (h t) φ + p t (divTest φ hφ)) * θ t := by
  rw [(hp.absolutelyContinuous hT φ hφ).integral_mul_deriv_eq_deriv_mul
    hθ.contDiffOn.absolutelyContinuousOnInterval]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hp.ae_equation hT φ hφ] with t ht hmem
  have hm := uIoc_subset_uIcc hmem
  rw [uIcc_of_le hT] at hm
  rw [(ht hm).deriv]

/-- Uniqueness of normalized pressure in the distributional sense. For
each scalar test the two time functions agree almost everywhere. -/
theorem unique_test (hp : FullMomentum ν T u h p) (hp' : FullMomentum ν T u h p')
    (hT : 0 ≤ T) (q : scalars) :
    (fun t => p t q) =ᵐ[volume.restrict (Icc 0 T)] (fun t => p' t q) := by
  let φ := physical (potential q)
  have hφ : IsSmooth φ := smooth_physical _
  have hd : divTest φ hφ = constant (AdjointScalar.mean q) - q := by
    apply Subtype.ext
    funext y
    have he := divTest_apply φ hφ (period • y)
    unfold φ at he
    rw [lift_physical] at he
    change _ = PhysicalStress.divergence (scale (potential q)) (period • y) at he
    rw [PeriodDifferential.divergence_rescale,inv_smul_smul₀ period_pos.ne',potential_div] at he
    exact he
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hp.ae_equation hT φ hφ,hp'.ae_equation hT φ hφ] with t ht ht' hmem
  have h := add_left_cancel ((ht hmem).unique (ht' hmem))
  rw [hd,map_sub,map_sub,hp.normalized,hp'.normalized,zero_sub,zero_sub] at h
  exact neg_injective h

end FullMomentum
end ControlFoundations.MomentumPressure
