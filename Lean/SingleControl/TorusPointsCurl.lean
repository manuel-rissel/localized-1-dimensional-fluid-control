module
public import SingleControl.TorusPointsAnnihilator
public import SingleControl.JointTraceFlux
public import SingleControl.TorusStress

/-! # The affine moments of a compact planar curl -/
@[expose] public noncomputable section
namespace SingleControl.TorusPoints
open Set Filter MeasureTheory FlowAnalysis
open Periodization PeriodicVortices PuncturedLattice LocalTorusForcing
open GreenPotentialAnalytic PeriodicLogarithmicPotential GreenHessianSingularity
open scoped Topology ContDiff
local notation "ℙ" => ℝ × ℝ
variable {ι : Type} [Fintype ι] {x e : ι → ℙ} {O : Set ℙ}

open ZeroMeanTests GreenLerayProjection GlobalVectorCalculus LocalCoreTransport
open Planar.Interior
open RealSmoothSobolev (SmoothField smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open ControlFoundations.AdjointScalar (curl)
variable {w : ℙ → ℙ} {f g : ℙ → ℝ}

theorem periodic_curl (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    planarCurl (periodizeVector 1 w) = periodize 1 (planarCurl w) := by
  have h₁ := compactSupport_first hc
  have h₂ := compactSupport_second hc
  have hi := h₂.fderiv_apply ℝ ((1,0) : ℙ)
  have hj := h₁.fderiv_apply ℝ ((0,1) : ℙ)
  funext x
  change fderiv ℝ (periodize 1 (fun q => (w q).2)) x (1,0) -
    fderiv ℝ (periodize 1 (fun q => (w q).1)) x (0,1) = _
  rw [fderiv_periodize_apply one_pos h₂ hw.snd,
    fderiv_periodize_apply one_pos h₁ hw.fst,← congrFun (periodize_sub one_pos hi hj) x]
  rfl

theorem compact_curl (hc : HasCompactSupport w) : HasCompactSupport (planarCurl w) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (planarCurl_tsupport_subset w)

theorem test_integrable (p : Four) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => p.eval x * f x) :=
  (p.smooth_eval.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left

theorem affine_vanish {p : Four} (hp : p.radial = 0) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (h₁ : (∫ y, (w y).1) = 0) (h₂ : (∫ y, (w y).2) = 0) :
    (∫ y, p.eval y * planarCurl w y) = 0 := by
  have h (f : ℙ → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
      (hz : (∫ y, f y) = 0) (d : ℙ) :
      (∫ y, p.eval y * fderiv ℝ f y d) = 0 := by
    rw [CompactLaplacianIntegration.integral_mul_directional _ _ p.smooth_eval hf hk]
    simp only [Four.derivative,Four.rigid,hp,mul_zero,zero_mul,add_zero,integral_const_mul,hz,neg_zero]
  have hval {f : ℙ → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (d : ℙ) :
      Integrable (fun y => p.eval y * fderiv ℝ f y d) :=
    test_integrable p ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      (hk.fderiv_apply ℝ d)
  change (∫ y, p.eval y * (fderiv ℝ (fun q => (w q).2) y (1,0) -
    fderiv ℝ (fun q => (w q).1) y (0,1))) = _
  simp_rw [mul_sub]
  rw [integral_sub (hval hw.snd (compactSupport_second hc) _)
    (hval hw.fst (compactSupport_first hc) _),h _ hw.snd (compactSupport_second hc) h₂,
    h _ hw.fst (compactSupport_first hc) h₁,sub_zero]

end SingleControl.TorusPoints

