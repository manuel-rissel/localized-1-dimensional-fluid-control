module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalPulseBounds
public import FlowAnalysis.PhysicalEnergyEvolution

@[expose] public section

/-!
# Actual error equation and L2 estimate for the hydrodynamic pulse

Subtracting the true linearized equation from the rescaled nonlinear
equation gives an error driven by the actual small viscous/quadratic
residual. This module proves that subtraction for the genuine physical
fields, their actual Sobolev realizations, and their true time derivatives.
It then discharges the error-energy and spatial residual estimates.

The remaining high-order uniform bound and existence/time regularity of
the trajectories remain explicit inputs. This is not an existence theorem.
-/

noncomputable section

namespace FlowAnalysis.HydrodynamicError

open Set
open TorusFourier TorusSobolev CoreTransportSobolev MixedLinearity Periodization
open PhysicalStress PhysicalQuadratic ViscousProfiles PhysicalScaling PhysicalEnergy
open PhysicalPulseBounds PhysicalEnergyEvolution

abbrev Plane := ℝ × ℝ

theorem planarSobolev_sub (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    planarSobolev m (fun p => u p - v p) (hu.sub hv)
      (fun p n => congrArg₂ (· - ·) (hup p n) (hvp p n)) =
      planarSobolev m u hu hup - planarSobolev m v hv hvp := by
  have h := planarSobolev_add m u (fun p => (-1 : ℝ) • v p) hu (hv.const_smul (-1 : ℝ))
    hup (fun p n => congrArg (fun w : Plane => (-1 : ℝ) • w) (hvp p n))
  rw [planarSobolev_smul] at h
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

theorem projectedMixed_sub_right (m : ℕ) (U u v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    projectedMixed m U (fun p => u p - v p) hU (hu.sub hv) hUp
      (fun p n => congrArg₂ (· - ·) (hup p n) (hvp p n)) =
      projectedMixed m U u hU hu hUp hup - projectedMixed m U v hU hv hUp hvp := by
  have h := projectedMixed_add_right m U u (fun p => (-1 : ℝ) • v p)
    hU hu (hv.const_smul (-1 : ℝ)) hUp hup
    (fun p n => congrArg (fun w : Plane => (-1 : ℝ) • w) (hvp p n))
  rw [projectedMixed_smul_right] at h
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

/-- Exact subtraction of the actual rescaled nonlinear and linearized
equations. The small residual is an independently defined physical term. -/
theorem error_equation (m : ℕ) (U w v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (wdot vdot g : Sobolev (m : ℝ)) (δ ν : ℝ)
    (hnonlinear : perturbationResidual m U w hU hw hUp hwp wdot g δ ν = 0)
    (hlinear : vdot + projectedMixed m U v hU hv hUp hvp = g) :
    wdot - vdot + projectedMixed m U (fun p => w p - v p) hU (hw.sub hv) hUp
      (fun p n => congrArg₂ (· - ·) (hwp p n) (hvp p n)) =
      -smallResidual m w hw hwp δ ν := by
  have hn : wdot + projectedMixed m U w hU hw hUp hwp +
      δ • (ν • viscousSobolev m w hw hwp) + δ • selfConvection m w hw hwp = g :=
    sub_eq_zero.mp hnonlinear
  rw [projectedMixed_sub_right m U w v hU hw hv hUp hwp hvp]
  calc
    _ = (wdot + projectedMixed m U w hU hw hUp hwp +
        δ • (ν • viscousSobolev m w hw hwp) + δ • selfConvection m w hw hwp) -
        (vdot + projectedMixed m U v hU hv hUp hvp) - smallResidual m w hw hwp δ ν := by
      unfold smallResidual
      module
    _ = _ := by rw [hn, hlinear, sub_self, zero_sub]

/-- The exact physical Navier--Stokes equation gives the rescaled remainder
equation through the already checked chain rule, rather than as a definition. -/
theorem perturbation_equation_of_physical_solution (m : ℕ) (U w : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (Udot wdot g : Sobolev (m : ℝ)) (δ ν r : ℝ) (hδ : δ ≠ 0)
    (hUd : HasDerivAt (fun t => planarSobolev m (U t) (hU t) (hUp t)) Udot r)
    (hwd : HasDerivAt (fun t => planarSobolev m (w t) (hw t) (hwp t)) wdot r)
    (hphysical : navierStokesResidual m (timeRescaledField U w δ (δ * r))
      (timeRescaledField_contDiff hU hw δ (δ * r))
      (timeRescaledField_periodic hUp hwp δ (δ * r))
      (deriv (timeRescaledSobolev m U w hU hw hUp hwp δ) (δ * r))
      (scaledAuxiliaryForce m (U r) (hU r) (hUp r) Udot g δ ν) ν = 0) :
    perturbationResidual m (U r) (w r) (hU r) (hw r) (hUp r) (hwp r) wdot g δ ν = 0 := by
  have h := physical_time_rescaled_residual m U w hU hw hUp hwp Udot wdot g δ ν r hδ hUd hwd
  rw [hphysical] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (inv_ne_zero hδ)

/-- Passage of a genuine Sobolev time derivative to its actual L2 field. -/
theorem hasDerivAt_underlying (m : ℕ) {w : ℝ → Sobolev (m : ℝ)}
    {wdot : Sobolev (m : ℝ)} {r : ℝ} (h : HasDerivAt w wdot r) :
    HasDerivAt (fun t => (w t).val) wdot.val r :=
  ((inclusion (m : ℝ) (Nat.cast_nonneg m)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r h

theorem difference_hasDerivAt (m : ℕ) (w v : ℝ → Plane → Plane)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p)
    {wdot vdot : Sobolev (m : ℝ)} {r : ℝ}
    (hwd : HasDerivAt (fun t => planarSobolev m (w t) (hw t) (hwp t)) wdot r)
    (hvd : HasDerivAt (fun t => planarSobolev m (v t) (hv t) (hvp t)) vdot r) :
    HasDerivAt (fun t => (planarSobolev m (fun p => w t p - v t p) ((hw t).sub (hv t))
      (fun p n => congrArg₂ (· - ·) (hwp t p n) (hvp t p n))).val) (wdot - vdot).val r := by
  have h := hasDerivAt_underlying m (hwd.sub hvd)
  convert h using 1
  funext t
  rw [planarSobolev_sub m (w t) (v t) (hw t) (hv t) (hwp t) (hvp t)]
  rfl

/-- The hydrodynamic pulse error is O(delta) in actual L2, with the
energy inequality and all spatial operator estimates proved internally. -/
theorem hydrodynamic_L2_error_le (m : ℕ) (U w v : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p)
    (hUd : ∀ t p, divergence (U t) p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (hvd : ∀ t p, divergence (v t) p = 0)
    (wdot vdot g : ℝ → Sobolev (m : ℝ)) {D M δ ν : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (hwt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w r) (hw r) (hwp r)) (wdot t) t)
    (hvt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (v r) (hv r) (hvp r)) (vdot t) t)
    (hstart : planarSobolev m (w 0) (hw 0) (hwp 0) = planarSobolev m (v 0) (hv 0) (hvp 0))
    (hnonlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      perturbationResidual m (U t) (w t) (hU t) (hw t) (hUp t) (hwp t) (wdot t) (g t) δ ν = 0)
    (hlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      vdot t + projectedMixed m (U t) (v t) (hU t) (hv t) (hUp t) (hvp t) = g t)
    (hhigh : ∀ t ∈ Ico (0 : ℝ) 1, ‖planarSobolev (m + 2) (w t) (hw t) (hwp t)‖ ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(planarSobolev m (w t) (hw t) (hwp t) - planarSobolev m (v t) (hv t) (hvp t)).val‖ ≤
        δ * ScaledEstimates.errorConstant (4 * D + 1) ((residualConstant m ν M) ^ 2) := by
  let e : ℝ → Plane → Plane := fun t p => w t p - v t p
  have he : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (e t) := fun t => (hw t).sub (hv t)
  have hep : ∀ t p n, e t (p + shift 1 n) = e t p :=
    fun t p n => congrArg₂ (· - ·) (hwp t p n) (hvp t p n)
  have hed : ∀ t p, divergence (e t) p = 0 := by
    intro t p
    rw [show e t = fun q => w t q - v t q from rfl,
      PeriodicCoreField.divergence_sub (hw t) (hv t), hwd, hvd, sub_self]
  have hE : ∀ t, planarSobolev m (e t) (he t) (hep t) =
      planarSobolev m (w t) (hw t) (hwp t) - planarSobolev m (v t) (hv t) (hvp t) :=
    fun t => planarSobolev_sub m (w t) (v t) (hw t) (hv t) (hwp t) (hvp t)
  have hbound := linearized_norm_error_le m U e hU he hUp hep hUd hed
    (fun t => (wdot t - vdot t).val) (fun t => -(smallResidual m (w t) (hw t) (hwp t) δ ν).val)
    hD (residualConstant_nonneg m hν hM) hδ hbackground
    (fun t ht => difference_hasDerivAt m w v hw hv hwp hvp (hwt t ht) (hvt t ht))
    (by rw [hE 0, hstart, sub_self]; rfl)
    (fun t ht => congrArg (fun q : Sobolev (m : ℝ) => q.val)
      (error_equation m (U t) (w t) (v t) (hU t) (hw t) (hv t) (hUp t) (hwp t) (hvp t)
        (wdot t) (vdot t) (g t) δ ν (hnonlinear t ht) (hlinear t ht)))
    (fun t ht => by
      rw [norm_neg]
      exact (underlying_norm_le (Nat.cast_nonneg m) _).trans
        (norm_smallResidual_le m (w t) (hw t) (hwp t) hδ hν (hhigh t ht)))
  simpa only [hE] using hbound

end FlowAnalysis.HydrodynamicError
