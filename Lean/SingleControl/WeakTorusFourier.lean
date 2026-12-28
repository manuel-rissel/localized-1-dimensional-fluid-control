module
public import SingleControl.WeakTorusCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Curl pairing and the viscous term on the torus -/

@[expose] public noncomputable section
namespace SingleControl.WeakTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
open TorusFourier FourierLeray TorusSobolev VorticityFourier TorusDerivatives TorusLaplacian PhysicalEnergy ViscousProfiles SmoothVorticity
open PhysicalEnergyEvolution (real_inner_symm complex_real_inner_smul_left)

theorem curl_symbol (k : Frequency) (a b : Coefficient)
    (ha : frequencyDivergence k a = 0) :
    inner ℂ (stokesSymbol k • a) b = inner ℂ (curlMultiplier k a) (curlMultiplier k b) := by
  have hd : symbol k 0*a 0 + symbol k 1*a 1 = 0 := by
    calc
      _ = (2*(Real.pi:ℂ)*Complex.I)*frequencyDivergence k a := by
        simp only [symbol,frequencyDivergence,Fin.sum_univ_two]
        ring
      _ = 0 := by rw [ha,mul_zero]
  refine Eq.trans (b := inner ℂ (curlMultiplier k a) (curlMultiplier k b) +
    (starRingEnd ℂ) (symbol k 0*a 0 + symbol k 1*a 1) *
      (symbol k 0*b 0 + symbol k 1*b 1)) ?_ (by rw [hd,map_zero,zero_mul,add_zero])
  simp only [PiLp.inner_apply,Fin.sum_univ_two,PiLp.smul_apply,smul_eq_mul,
    RCLike.inner_apply, curlMultiplier_apply_zero, curlMultiplier_apply_one,
    stokesSymbol, map_neg,map_sub,map_pow,map_mul,map_add,map_zero,symbol_conj]
  ring

theorem stokes_curl (u v : SmoothField) (hu : u ∈ solenoidalFields) :
    inner ℂ (viscousSobolev 0 u (RealSmoothSobolev.smooth u) (periodic u)).val (realize 0 v).val =
      inner ℂ (curl (smooth u)) (curl (smooth v)) := by
  have hd := (leray_eq_self_iff _).mp (TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero
    u (RealSmoothSobolev.smooth u) (periodic u) hu)
  rw [viscousSobolev_eq_smooth, SmoothSobolev.ofSmoothVector_underlying,
    curl_smooth, curl_smooth, RealCurl.realize_field, RealCurl.realize_field,
    ← fourier.inner_map_map, lp.inner_eq_tsum]
  change _ = inner ℂ (curlNat 0 (realize 1 u)).val (curlNat 0 (realize 1 v)).val
  conv_rhs => rw [← fourier.inner_map_map,lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  rw [negativeLaplacianSmooth_fourier,curlNat_fourier,curlNat_fourier]
  exact curl_symbol k _ _ (hd k)

private theorem scaled_pairing (u v : SmoothField) :
    pairing (PeriodL2.smooth period_pos
      (PeriodControl.laplacianField (PeriodGeometry.rescale period_pos u)))
      (PeriodL2.smooth period_pos (PeriodGeometry.rescale period_pos v)) =
    (inner ℂ (ViscousProfiles.viscousSobolev 0 u (RealSmoothSobolev.smooth u) (periodic u)).val
      (realize 0 v).val).re := by
  have hA : PeriodFourier.realize period_pos 0
      (PeriodControl.laplacianField (PeriodGeometry.rescale period_pos u)) =
      period⁻¹ • ViscousProfiles.viscousSobolev 0 u (RealSmoothSobolev.smooth u) (periodic u) := by
    change realize 0 (PeriodGeometry.pullback period_pos (PeriodControl.laplacianField
      (PeriodGeometry.rescale period_pos u))) = _
    rw [PeriodControl.pullback_laplacian_rescale, map_smul]
    rfl
  unfold Registry.pairing
  erw [← (PeriodL2.pullback period_pos).inner_map_map,
    PeriodL2.pullback_smooth period_pos _ 0, PeriodL2.pullback_smooth period_pos _ 0,
    hA, PeriodFourier.realize_rescale]
  change (inner ℂ (period⁻¹ • (ViscousProfiles.viscousSobolev 0 u
    (RealSmoothSobolev.smooth u) (periodic u)).val) (period • (realize 0 v).val)).re = _
  erw [complex_real_inner_smul_left, real_inner_symm, complex_real_inner_smul_left,
    real_inner_symm, ← mul_assoc, inv_mul_cancel₀ period_pos.ne',one_mul]

def curlPair (x y : H1) : ℝ := (inner ℂ (curl x) (curl y)).re

theorem diffusion_eq (u : H1) (hu : u ∈ V1) (v : SmoothField) :
    diffusion u.val (test v) = curlPair u (smooth v) := by
  obtain ⟨a,ha,hl⟩ := dense u hu
  have h := ((WeakLimit.continuous_diffusion _ (MomentumPressure.smooth_physical v)).tendsto
    u.val).comp ((continuous_val.tendsto u).comp hl)
  have g := Complex.continuous_re.continuousAt.tendsto.comp
    (((curl_continuous.tendsto u).comp hl).inner (𝕜 := ℂ) (tendsto_const_nhds (x := curl (smooth v))))
  apply tendsto_nhds_unique h
  apply g.congr'
  filter_upwards with n
  change (inner ℂ (curl (smooth (a n))) (curl (smooth v))).re =
    diffusion (smooth (a n)).val (test v)
  rw [smooth_val, ← stokes_curl _ _ (ha n)]
  exact ((TestDiffusion.identity (PeriodGeometry.rescale period_pos (a n))
    (PeriodGeometry.rescale period_pos v)).trans (scaled_pairing (a n) v)).symm

end SingleControl.WeakTorus
