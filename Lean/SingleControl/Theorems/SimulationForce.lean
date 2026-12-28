module
public import SingleControl.Theorems.SimulationMesh

/-! # The force balancing a smooth velocity before the pressure projection -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation
open Set MeasureTheory Auxiliary LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.GlobalBackgroundEvolution (timeDerivative hasDerivAt_timeDerivative)
open FlowAnalysis.ViscousProfiles (negativeLaplacian)
open FlowAnalysis.PhysicalStress (transport)
open scoped ContDiff

variable {u D : ℝ → Plane → Plane} {s t k A B : ℝ}

def force (ν : ℝ) (u : ℝ → Plane → Plane) (t : ℝ) (x : Plane) :=
  timeDerivative u t x + ν • negativeLaplacian (u t) x + transport (u t) (u t) x

theorem dt_joint (hu : Smooth u) : Smooth (timeDerivative u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem force_joint (ν : ℝ) (hu : Smooth u) : Smooth (force ν u) :=
  ((dt_joint hu).add ((lap_joint hu).const_smul ν)).add (transport_joint hu hu)

/-- The smooth force changes by the deleted auxiliary force and the
negative of the residual change. No regularity on the ambient force enters. -/
theorem corrected_force (ν : ℝ) (hu : Smooth u) (hd : Smooth D) (s t : ℝ) :
    force ν (fun r => u r - primitive D s r) t =
      force ν u t - D t - changeField ν (u t) (primitive D s t) := by
  funext x
  have he := (hasDerivAt_timeDerivative _ (corrected_joint hu hd s) t x).unique
    (corrected_dt hd s (hasDerivAt_timeDerivative _ hu t x))
  have h := residual_change (slice hu t) (slice (primitive_joint hd s) t) ν
    0 (D t x) (timeDerivative u t x) x
  simp only [force,he,Pi.sub_apply,← h,Auxiliary.residual]
  abel

def magnitude (K : Set Plane) [CompactSpace K] (hu : Smooth u) (t : ℝ) :=
  ‖gradient K (slice hu t)‖

theorem absolute_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (s t : ℝ) :
    (∫ v in (0:ℝ)..t-s, f (s+v)) = ∫ v in s..t, f v := by
  rw [intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]

theorem enlarge_residual {E : Type} [NormedAddCommGroup E]
    {U F C : ℝ → E} (hst : s ≤ t) (hk : 0 ≤ k)
    (hf : IntegrableOn F (Icc s t)) (hc : Continuous C) (he : ∀ v, U v = F v + C v) :
    (∫ v in s..t, k * ‖U v‖) ≤
      (∫ v in s..t, k * ‖F v‖) + ∫ v in s..t, k * ‖C v‖ := by
  have hF := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hf
  have hC : IntervalIntegrable C volume s t := hc.intervalIntegrable s t
  have hU : IntervalIntegrable U volume s t := (funext he).symm ▸
    (show IntervalIntegrable (fun v => F v + C v) volume s t from hF.add hC)
  rw [← intervalIntegral.integral_add (hF.norm.const_mul _) (hC.norm.const_mul _)]
  refine intervalIntegral.integral_mono_on hst (hU.norm.const_mul _)
    ((hF.norm.const_mul _).add (hC.norm.const_mul _)) (fun v _ => ?_)
  rw [he,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hk

theorem accumulate {A B s t e d m r p q c : ℝ} (h : Estimate p q e d)
    (he : 0 ≤ e) (hc : Costs B A s t c (p-m)) (hr : q ≤ r+c) :
    Estimate (m+A*(t-s)) (r+B*(t-s)) e d :=
  h.weaken he (by linarith only [(le_abs_self _).trans hc.bound.2])
    (hr.trans (add_le_add le_rfl hc.bound.1))

end SingleControl.Theorems.Simulation
