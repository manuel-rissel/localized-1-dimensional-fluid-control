module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.StationaryReturn
public import FlowAnalysis.PhysicalReturnReference

/-!
# Injection during an affine linearized Euler return

The unforced displacement parameter runs from zero to minus one and back.
The amplitude of a second solution is increased only while this parameter
is constant at minus one. During the inward motion, this second solution
runs from W(0) to W(1). Its only forcing is a multiple of W(0).

The correction K belongs to the kernel of the mixed convection with Y.
It appears in the linearized equation as a time derivative along the
return clock, so its contribution vanishes at both endpoints. No control
in the direction K is used in the injection step.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.InjectedReturn

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalStress
open CoreTransportSobolev MixedLinearity ReturnClock PhysicalEnergy
open ControlFoundations.StationaryReturn

abbrev Plane := ℝ × ℝ

def background (Y : SmoothField) (t : ℝ) : SmoothField := returnPulse t • Y

def backgroundDerivative (m : ℕ) (Y : SmoothField) (t : ℝ) : Sobolev (m : ℝ) :=
  deriv returnPulse t • realize m Y

theorem background_hasDerivAt (m : ℕ) (Y : SmoothField) (t : ℝ) :
    HasDerivAt (fun r => realize m (background Y r))
      (backgroundDerivative m Y t) t := by
  simpa only [background, map_smul, backgroundDerivative] using
    ((returnPulse_contDiff.differentiable (by simp) t).hasDerivAt.smul_const (realize m Y))

theorem background_divergence (Y : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0) (t : ℝ) (p : Plane) :
    divergence (background Y t : Plane → Plane) p = 0 := by
  rw [background, PhysicalPhaseSpace.divergence_smul, hY, mul_zero]

@[simp] theorem background_zero (Y : SmoothField) : background Y 0 = 0 := by
  rw [background, returnPulse_eq_zero_left (by norm_num), zero_smul]

@[simp] theorem background_one (Y : SmoothField) : background Y 1 = 0 := by
  rw [background, returnPulse_eq_zero_right (by norm_num), zero_smul]

theorem exists_background_derivative_bound (Y : SmoothField) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      derivativeBound (background Y t : Plane → Plane) ≤ D := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    returnPulse_contDiff.continuous.continuousOn
  have hY : 0 ≤ derivativeBound (Y : Plane → Plane) :=
    derivativeBound_nonneg _ (smooth _)
  refine ⟨max 0 B * derivativeBound (Y : Plane → Plane),
    mul_nonneg (le_max_left _ _) hY, ?_⟩
  intro t ht
  have hpulse : |returnPulse t| ≤ max 0 B := by
    simpa only [Real.norm_eq_abs] using (hB t ht).trans (le_max_right 0 B)
  exact (PhysicalReturnReference.derivativeBound_smul_le (returnPulse t) Y).trans
    (mul_le_mul_of_nonneg_right hpulse hY)

def injected (W : ℝ → SmoothField) (amp t : ℝ) : SmoothField :=
  (amp * injectionClock t) • W (inboundClock t)

def state (Y v K : SmoothField) (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (W : ℝ → SmoothField) (amp t : ℝ) : SmoothField :=
  returnField Y v K hY t + injected W amp t

def source (m : ℕ) (K : SmoothField) (W : ℝ → SmoothField) (amp t : ℝ) :
    Sobolev (m : ℝ) :=
  returnPulse t • realize m K + (amp * injectionPulse t) • realize m (W 0)

def stateDerivative (m : ℕ) (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (W : ℝ → SmoothField) (amp t : ℝ) : Sobolev (m : ℝ) :=
  source m K W amp t - projectedMixed m (background Y t) (state Y v K hY W amp t)
    (smooth _) (smooth _) (periodic _) (periodic _)

theorem source_contDiff (m : ℕ) (K : SmoothField) (W : ℝ → SmoothField) (amp : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (source m K W amp) :=
  (returnPulse_contDiff.smul contDiff_const).add
    ((contDiff_const.mul injectionPulse_contDiff).smul contDiff_const)

theorem source_continuous (m : ℕ) (K : SmoothField) (W : ℝ → SmoothField) (amp : ℝ) :
    Continuous (source m K W amp) :=
  (source_contDiff m K W amp).continuous

theorem state_initial (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (W : ℝ → SmoothField) (amp : ℝ)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    state Y v K hY W amp 0 = v := by
  simp only [state, (returnField_endpoints Y v K hY hv).1, injected,
    injectionClock_zero, mul_zero, zero_smul, add_zero]

theorem state_terminal (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (W : ℝ → SmoothField) (amp : ℝ)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    state Y v K hY W amp 1 = v + amp • W 1 := by
  simp only [state, (returnField_endpoints Y v K hY hv).2, injected,
    injectionClock_one, inboundClock_one, mul_one]

theorem state_divergence (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (W : ℝ → SmoothField) (amp : ℝ)
    (hK : ∀ p, divergence (K : Plane → Plane) p = 0)
    (hWd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, divergence (W s : Plane → Plane) p = 0)
    (t : ℝ) (p : Plane) :
    divergence (state Y v K hY W amp t : Plane → Plane) p = 0 := by
  rw [state, PhysicalPhaseSpace.divergence_add, returnField,
    affineField_divergence Y v K hY hK, injected, PhysicalPhaseSpace.divergence_smul,
    hWd _ (inboundClock_mem_Icc t), mul_zero, add_zero]

/-- The moving part solves exactly the equation with source supported in
the direction of its initial velocity. -/
theorem injected_hasDerivAt (m : ℕ) (Y : SmoothField) (W : ℝ → SmoothField) (amp : ℝ)
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => realize m (W r))
      (-projectedMixed m Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s)
    (t : ℝ) :
    HasDerivAt (fun r => realize m (injected W amp r))
      ((amp * injectionPulse t) • realize m (W 0) -
        projectedMixed m (background Y t) (injected W amp t)
          (smooth _) (smooth _) (periodic _) (periodic _)) t := by
  have htime := (hW _ (inboundClock_mem_Icc t)).scomp t (inboundClock_hasDerivAt t)
  have h := ((injectionClock_hasDerivAt t).const_mul amp).fun_smul htime
  have hfront : (amp * injectionPulse t) • realize m (W (inboundClock t)) =
      (amp * injectionPulse t) • realize m (W 0) := by
    rcases injectionPulse_eq_zero_or_inboundClock_eq_zero t with hβ | hq
    · simp only [hβ, mul_zero, zero_smul]
    · rw [hq]
  have hm : projectedMixed m (background Y t) (injected W amp t)
      (smooth _) (smooth _) (periodic _) (periodic _) =
      ((amp * injectionClock t) * inboundPulse t) •
        projectedMixed m Y (W (inboundClock t)) (smooth _) (smooth _) (periodic _) (periodic _) := by
    change projectedMixed m (background Y t)
      (fun p => (amp * injectionClock t) • (W (inboundClock t) : Plane → Plane) p)
      _ _ _ _ = _
    rw [projectedMixed_smul_right m (background Y t) (W (inboundClock t))
      (smooth _) (smooth _) (periodic _) (periodic _) (amp * injectionClock t)]
    change (amp * injectionClock t) • projectedMixed m
      (fun p => returnPulse t • (Y : Plane → Plane) p) (W (inboundClock t)) _ _ _ _ = _
    rw [projectedMixed_smul_left m Y (W (inboundClock t))
      (smooth _) (smooth _) (periodic _) (periodic _) (returnPulse t), smul_smul,
      mul_assoc, injectionClock_mul_returnPulse, ← mul_assoc]
  simp only [Function.comp_def, smul_neg, smul_smul, hfront] at h
  rw [hm, sub_eq_add_neg]
  simpa only [injected, map_smul, add_comm] using h

/-- Full projected equation of the injected affine return, at every
Sobolev order at which the kernel identity and the moving solution hold. -/
theorem state_hasDerivAt (m : ℕ) (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (W : ℝ → SmoothField) (amp : ℝ)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    (hkernel : projectedMixed m Y K (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => realize m (W r))
      (-projectedMixed m Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s)
    (t : ℝ) :
    HasDerivAt (fun r => realize m (state Y v K hY W amp r))
      (stateDerivative m Y v K hY W amp t) t := by
  have hr : HasDerivAt (fun r => realize m (returnField Y v K hY r))
      (returnPulse t • realize m K -
        projectedMixed m (background Y t) (returnField Y v K hY t)
          (smooth _) (smooth _) (periodic _) (periodic _)) t :=
    returnField_hasDerivAt Y v K hY hv m hkernel t
  have hi := injected_hasDerivAt m Y W amp hW t
  have hsum := hr.add hi
  have hadd : projectedMixed m (background Y t) (state Y v K hY W amp t)
      (smooth _) (smooth _) (periodic _) (periodic _) =
      projectedMixed m (background Y t) (returnField Y v K hY t)
        (smooth _) (smooth _) (periodic _) (periodic _) +
      projectedMixed m (background Y t) (injected W amp t)
        (smooth _) (smooth _) (periodic _) (periodic _) :=
    projectedMixed_add_right m (background Y t) (returnField Y v K hY t) (injected W amp t)
      (smooth _) (smooth _) (smooth _) (periodic _) (periodic _) (periodic _)
  have hpath : (fun r => realize m (state Y v K hY W amp r)) =
      (fun r => realize m (returnField Y v K hY r)) +
      (fun r => realize m (injected W amp r)) := by
    funext r
    exact map_add (realize m) _ _
  rw [hpath, stateDerivative, hadd, source]
  convert hsum using 1
  abel

theorem state_equation (m : ℕ) (Y v K : SmoothField)
    (hY : ∀ p, divergence (Y : Plane → Plane) p = 0)
    (W : ℝ → SmoothField) (amp t : ℝ) :
    stateDerivative m Y v K hY W amp t +
      projectedMixed m (background Y t) (state Y v K hY W amp t)
        (smooth _) (smooth _) (periodic _) (periodic _) = source m K W amp t :=
  sub_add_cancel _ _

end ControlFoundations.InjectedReturn
