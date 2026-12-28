module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SingularPeriodization
public import FlowAnalysis.RealPeriodicPoisson

@[expose] public section

/-!
# A periodic scalar logarithmic potential

This module joins the compact logarithmic parametrix to a genuine smooth
periodic Poisson correction.  The resulting scalar function has constant
classical Laplacian off the lattice and its local logarithmic expansion
has an actual smooth remainder.  Its Hessian is therefore analytic and
is detected by a localized zero-mean test in every nonempty open region
avoiding the lattice poles.

The distributional normalization and the representation of the Leray
projection by the potential's Hessian are separate statements.  They
are not consequences claimed by this module.
-/

noncomputable section

namespace FlowAnalysis.PeriodicLogarithmicPotential

open Set Filter
open scoped Topology
open Periodization PuncturedLattice PlanarHarmonic GreenPotentialAnalytic
open GreenHessianSingularity LogarithmicParametrix SingularPeriodization

def correctedPotential (b : ContDiffBump (0 : Plane)) (ψ : Plane → ℝ) (p : Plane) : ℝ :=
  periodize 1 (truncatedLog b) p + ψ p

theorem correctedPotential_contDiffOn (b : ContDiffBump (0 : Plane))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (correctedPotential b ψ) (offPoles 1 0) :=
  (periodizedLog_contDiffOn zero_lt_one b).add hψ.contDiffOn

theorem correctedPotential_periodic (b : ContDiffBump (0 : Plane))
    {ψ : Plane → ℝ} (hψp : ∀ p n, ψ (p + shift 1 n) = ψ p) (p : Plane) (n : Lattice) :
    correctedPotential b ψ (p + shift 1 n) = correctedPotential b ψ p := by
  simp only [correctedPotential, periodize_shift, hψp]

theorem correctedPotential_laplacian (b : ContDiffBump (0 : Plane))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (c : ℝ)
    (hpoisson : ∀ p, coordinateLaplacian ψ p = c - periodize 1 (residual b) p)
    {p : Plane} (hp : p ∈ offPoles 1 0) :
    coordinateLaplacian (correctedPotential b ψ) p = c := by
  have hlog : ContDiffAt ℝ 2 (periodize 1 (truncatedLog b)) p :=
    ((periodizedLog_contDiffOn zero_lt_one b).of_le (by norm_cast)).contDiffAt
      ((offPoles_isOpen (by norm_num : (1 : ℝ) ≠ 0) 0).mem_nhds hp)
  change coordinateLaplacian (fun q => periodize 1 (truncatedLog b) q + ψ q) p = c
  rw [coordinateLaplacian_add hlog
    (contDiff_infty.mp hψ 2).contDiffAt,
    periodizedLog_laplacian zero_lt_one b hp, hpoisson]
  ring

theorem correctedPotential_log_expansion (b : ContDiffBump (0 : Plane))
    (hmargin : b.rOut + b.rIn ≤ 1) (ψ : Plane → ℝ)
    {p : Plane} (hp : p ∈ Metric.ball (0 : Plane) b.rIn) :
    correctedPotential b ψ p = GreenLogarithm.logRadius p + ψ p := by
  rw [correctedPotential, periodizedLog_eq_log_on_inner_ball zero_lt_one b hmargin hp]

theorem correctedPotential_hessian_analytic (b : ContDiffBump (0 : Plane))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (c : ℝ)
    (hpoisson : ∀ p, coordinateLaplacian ψ p = c - periodize 1 (residual b) p)
    (e : Plane) :
    AnalyticOnNhd ℝ (fun p => hessianColumn (correctedPotential b ψ) p e) (offPoles 1 0) :=
  hessianColumn_analyticOnNhd_offPoles (by norm_num) 0
    ((correctedPotential_contDiffOn b hψ).of_le (by norm_cast)) c
    (fun p hp => correctedPotential_laplacian b hψ c hpoisson hp) e

/-- This assembly theorem is instantiated below with the constructed smooth
inverse Laplacian.  Its only correction equation is the scalar Poisson
equation displayed explicitly here. -/
theorem correctedPotential_test_detection (b : ContDiffBump (0 : Plane))
    (hmargin : b.rOut + b.rIn ≤ 1) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (c : ℝ)
    (hpoisson : ∀ p, coordinateLaplacian ψ p = c - periodize 1 (residual b) p)
    {O : Set Plane} (hO : IsOpen O) (hne : O.Nonempty) (hOoff : O ⊆ offPoles 1 0)
    {e : Plane} (he : e ≠ 0) :
    ∃ φ : Plane → ℝ, ZeroMeanTests.IsTest O φ ∧ (∫ p, φ p) = 0 ∧
      ((∫ p, φ p * (hessianColumn (correctedPotential b ψ) p e).1) ≠ 0 ∨
        (∫ p, φ p * (hessianColumn (correctedPotential b ψ) p e).2) ≠ 0) := by
  apply exists_zero_mean_test_detecting_actual_hessian zero_lt_one hO hne hOoff
    ((correctedPotential_contDiffOn b hψ).of_le (by norm_cast)) c
    (fun p hp => correctedPotential_laplacian b hψ c hpoisson hp)
    (contDiff_infty.mp hψ 2).contDiffAt (a := 1) (by norm_num) b.rIn_pos
    (fun p hp _ => ?_) he
  simpa only [one_smul] using correctedPotential_log_expansion b hmargin ψ hp

/-- Fixed radii leave a strict margin between distinct unit-lattice poles. -/
def cutoff : ContDiffBump (0 : Plane) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

def periodicResidual : Plane → ℝ := periodize 1 (residual cutoff)

theorem periodicResidual_contDiff : ContDiff ℝ (⊤ : ℕ∞) periodicResidual :=
  periodizedResidual_contDiff zero_lt_one cutoff

theorem periodicResidual_periodic (p : Plane) (n : Lattice) :
    periodicResidual (p + shift 1 n) = periodicResidual p :=
  periodize_shift 1 (residual cutoff) p n

/-- The correction is an actual function manufactured by convergent smooth
Fourier synthesis, not a solution supplied as an assumption. -/
def correction : Plane → ℝ :=
  RealPeriodicPoisson.realInverseLaplacian periodicResidual periodicResidual_contDiff
    periodicResidual_periodic

def laplacianConstant : ℝ :=
  RealPeriodicPoisson.realMean periodicResidual periodicResidual_contDiff
    periodicResidual_periodic

def potential : Plane → ℝ := correctedPotential cutoff correction

theorem correction_contDiff : ContDiff ℝ (⊤ : ℕ∞) correction :=
  RealPeriodicPoisson.realInverseLaplacian_contDiff periodicResidual periodicResidual_contDiff
    periodicResidual_periodic

theorem correction_periodic (p : Plane) (n : Lattice) :
    correction (p + shift 1 n) = correction p :=
  RealPeriodicPoisson.realInverseLaplacian_periodic periodicResidual periodicResidual_contDiff
    periodicResidual_periodic p n

theorem correction_laplacian (p : Plane) :
    coordinateLaplacian correction p = laplacianConstant - periodicResidual p :=
  RealPeriodicPoisson.coordinateLaplacian_realInverseLaplacian periodicResidual
    periodicResidual_contDiff periodicResidual_periodic p

theorem potential_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) potential (offPoles 1 0) :=
  correctedPotential_contDiffOn cutoff correction_contDiff

theorem potential_periodic (p : Plane) (n : Lattice) :
    potential (p + shift 1 n) = potential p :=
  correctedPotential_periodic cutoff correction_periodic p n

theorem potential_laplacian {p : Plane} (hp : p ∈ offPoles 1 0) :
    coordinateLaplacian potential p = laplacianConstant :=
  correctedPotential_laplacian cutoff correction_contDiff laplacianConstant correction_laplacian hp

theorem potential_log_expansion {p : Plane} (hp : p ∈ Metric.ball (0 : Plane) (1 / 8)) :
    potential p = GreenLogarithm.logRadius p + correction p :=
  correctedPotential_log_expansion cutoff (by norm_num [cutoff]) correction hp

theorem potential_hessian_analytic (e : Plane) :
    AnalyticOnNhd ℝ (fun p => hessianColumn potential p e) (offPoles 1 0) :=
  correctedPotential_hessian_analytic cutoff correction_contDiff laplacianConstant
    correction_laplacian e

/-- An unconditional detection theorem for the constructed potential.
The only hypotheses concern the test region and the nonzero direction;
no Green potential, elliptic solution, singular expansion or analyticity
is assumed. Identification with the Leray kernel remains separate. -/
theorem potential_hessian_test_detection {O : Set Plane} (hO : IsOpen O)
    (hne : O.Nonempty) (hOoff : O ⊆ offPoles 1 0) {e : Plane} (he : e ≠ 0) :
    ∃ φ : Plane → ℝ, ZeroMeanTests.IsTest O φ ∧ (∫ p, φ p) = 0 ∧
      ((∫ p, φ p * (hessianColumn potential p e).1) ≠ 0 ∨
        (∫ p, φ p * (hessianColumn potential p e).2) ≠ 0) :=
  correctedPotential_test_detection cutoff (by norm_num [cutoff]) correction_contDiff
    laplacianConstant correction_laplacian hO hne hOoff he

theorem potential_hessian_not_constant_near_pole {e : Plane} (he : e ≠ 0) :
    ¬ ∃ v : Plane, ∀ᶠ p in 𝓝[≠] (0 : Plane), hessianColumn potential p e = v := by
  apply hessianColumn_not_constant_near_pole (a := 1) (r := 1 / 8)
    (by norm_num) (by norm_num) (contDiff_infty.mp correction_contDiff 2).contDiffAt
    (fun p hp _ => ?_) he
  simpa only [one_smul] using potential_log_expansion hp

end FlowAnalysis.PeriodicLogarithmicPotential
