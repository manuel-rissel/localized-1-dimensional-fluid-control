module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalStress
public import FlowAnalysis.PeriodicVortices
public import FlowAnalysis.Radial

@[expose] public section

/-!
# Actual solenoidal vortices and their mixed transport

The coordinate slice computations for radial vortices are identified with
the actual planar Fréchet divergence.  This proves solenoidality of the
constructed compact seed and both physically translated lens vortices.
The already proved derivative interchange for periodization then transports
the same identity to the actual periodic physical fields.  No separation of
lattice images is needed for this linear differential identity.
-/

noncomputable section

namespace FlowAnalysis.VortexTransport

open PhysicalStress Periodization PeriodicVortices

abbrev Plane := ℝ × ℝ

theorem fderiv_first_eq_deriv_slice {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (1, 0) = deriv (fun t => f (t, p.2)) p.1 := by
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv.symm

theorem fderiv_second_eq_deriv_slice {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (0, 1) = deriv (fun t => f (p.1, t)) p.2 := by
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm

theorem divergence_eq_slices {u : Plane → Plane} {p : Plane}
    (hu : DifferentiableAt ℝ u p) :
    divergence u p = deriv (fun t => (u (t, p.2)).1) p.1 +
      deriv (fun t => (u (p.1, t)).2) p.2 := by
  exact congrArg₂ (· + ·) (fderiv_first_eq_deriv_slice hu.fst)
    (fderiv_second_eq_deriv_slice hu.snd)

/-- The cutoff seed is solenoidal for the actual Fréchet divergence. -/
theorem smallW_divergence (R : ℝ) (p : Plane) : divergence (Cutoff.smallW R) p = 0 := by
  rw [divergence_eq_slices ((Cutoff.smallW_contDiff R).differentiable (by simp) p)]
  exact Radial.radial_divergence_zero
    ((Cutoff.seedCoefficient_contDiff R).differentiable (by simp) (p.1 ^ 2 + p.2 ^ 2))

theorem divergence_translate (u : Plane → Plane) (c p : Plane) :
    divergence (fun q => u (q + c)) p = divergence u (p + c) := by
  exact congrArg₂ (· + ·)
    (congrArg (fun A : Plane →L[ℝ] ℝ => A (1, 0))
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => (u q).1) (x := p) c))
    (congrArg (fun A : Plane →L[ℝ] ℝ => A (0, 1))
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => (u q).2) (x := p) c))

theorem vortexMinus_contDiff (a : Circle) (R η : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (LensRotation.vortexMinus a R η) :=
  (Cutoff.smallW_contDiff R).comp (contDiff_id.add contDiff_const)

theorem vortexPlus_contDiff (a : Circle) (R η : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (LensRotation.vortexPlus a R η) :=
  (Cutoff.smallW_contDiff R).comp (contDiff_id.sub contDiff_const)

theorem vortexMinus_divergence (a : Circle) (R η : ℝ) (p : Plane) :
    divergence (LensRotation.vortexMinus a R η) p = 0 := by
  change divergence (fun q => Cutoff.smallW R
    (q + LensRotation.rotation a ((2 * R - η) / 2, 0))) p = 0
  rw [divergence_translate, smallW_divergence]

theorem vortexPlus_divergence (a : Circle) (R η : ℝ) (p : Plane) :
    divergence (LensRotation.vortexPlus a R η) p = 0 := by
  change divergence (fun q => Cutoff.smallW R
    (q - LensRotation.rotation a ((2 * R - η) / 2, 0))) p = 0
  simp_rw [sub_eq_add_neg]
  rw [divergence_translate, smallW_divergence]

/-- The actual mixed stress of the concrete planar lens vortices has exactly
the mixed transport divergence used in the Navier–Stokes quadratic term. -/
theorem mixedStress_vortices (a : Circle) (R η : ℝ) (p : Plane) :
    stressDivergence (mixedStress (LensRotation.vortexMinus a R η)
      (LensRotation.vortexPlus a R η)) p =
      transport (LensRotation.vortexMinus a R η) (LensRotation.vortexPlus a R η) p +
        transport (LensRotation.vortexPlus a R η) (LensRotation.vortexMinus a R η) p :=
  mixedStress_divergence_of_solenoidal
    ((vortexMinus_contDiff a R η).differentiable (by simp) p)
    ((vortexPlus_contDiff a R η).differentiable (by simp) p)
    (vortexMinus_divergence a R η p) (vortexPlus_divergence a R η p)

/-- The actual divergence commutes with the locally finite periodization. -/
theorem divergence_periodizeVector {L B : ℝ} (hL : 0 < L) {u : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hs : ∀ p, u p ≠ 0 → ‖p‖ ≤ B) (p : Plane) :
    divergence (periodizeVector L u) p = periodize L (divergence u) p := by
  have hc₁ := hasCompactSupport_of_support_bound (fst_support_bound hs)
  have hc₂ := hasCompactSupport_of_support_bound (snd_support_bound hs)
  change fderiv ℝ (periodize L (fun q => (u q).1)) p (1, 0) +
    fderiv ℝ (periodize L (fun q => (u q).2)) p (0, 1) = _
  rw [fderiv_periodize_apply hL hc₁ hu.fst, fderiv_periodize_apply hL hc₂ hu.snd]
  exact (congrFun (periodize_add hL (hc₁.fderiv_apply ℝ (1, 0))
    (hc₂.fderiv_apply ℝ (0, 1))) p).symm

theorem divergence_periodizeVector_zero {L B : ℝ} (hL : 0 < L) {u : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hs : ∀ p, u p ≠ 0 → ‖p‖ ≤ B)
    (hd : ∀ p, divergence u p = 0) (p : Plane) :
    divergence (periodizeVector L u) p = 0 := by
  rw [divergence_periodizeVector hL hu hs]
  have he : divergence u = fun _ => 0 := funext hd
  rw [he, periodize_zero]

theorem periodicVortexMinus_divergence (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (η : ℝ) (p : Plane) :
    divergence (periodicVortexMinus a L R η) p = 0 :=
  divergence_periodizeVector_zero hL (vortexMinus_contDiff a R η)
    (vortexMinus_support a hR η) (vortexMinus_divergence a R η) p

theorem periodicVortexPlus_divergence (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (η : ℝ) (p : Plane) :
    divergence (periodicVortexPlus a L R η) p = 0 :=
  divergence_periodizeVector_zero hL (vortexPlus_contDiff a R η)
    (vortexPlus_support a hR η) (vortexPlus_divergence a R η) p

theorem mixedStress_periodicVortices (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (η : ℝ) (p : Plane) :
    stressDivergence (mixedStress (periodicVortexMinus a L R η)
      (periodicVortexPlus a L R η)) p =
      transport (periodicVortexMinus a L R η) (periodicVortexPlus a L R η) p +
        transport (periodicVortexPlus a L R η) (periodicVortexMinus a L R η) p :=
  mixedStress_divergence_of_solenoidal
    ((periodicVortexMinus_contDiff a hL hR η).differentiable (by simp) p)
    ((periodicVortexPlus_contDiff a hL hR η).differentiable (by simp) p)
    (periodicVortexMinus_divergence a hL hR η p)
    (periodicVortexPlus_divergence a hL hR η p)

theorem mixedStress_contDiff {u v : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (e : PhysicalStress.Entry) :
    ContDiff ℝ (⊤ : ℕ∞) (mixedStress u v e) := by
  cases e with
  | nn => exact (hu.fst.mul hv.fst).add (hv.fst.mul hu.fst)
  | ee => exact (hu.snd.mul hv.snd).add (hv.snd.mul hu.snd)
  | ne => exact (hu.fst.mul hv.snd).add (hv.fst.mul hu.snd)

theorem directional_const_mul {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (c : ℝ) (d p : Plane) :
    directional (fun q => c * f q) d p = c * directional f d p := by
  have h := (((hf.differentiable (by simp)) p).hasFDerivAt.fun_const_smul c).fderiv
  simpa only [directional, smul_apply, smul_eq_mul] using
    congrArg (fun A : Plane →L[ℝ] ℝ => A d) h

theorem stressDivergence_const_mul {S : PhysicalStress.Entry → Plane → ℝ}
    (hS : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (S e)) (c : ℝ) (p : Plane) :
    stressDivergence (fun e q => c * S e q) p = c • stressDivergence S p := by
  simp only [stressDivergence, directional_const_mul (hS _), Prod.smul_mk,
    smul_eq_mul, mul_add]

/-- The normalized planar lens stress is the actual mixed quadratic
transport, with precisely the same mass normalization. -/
theorem kernel_stressDivergence_eq_transport (a : Circle) (R η : ℝ) (p : Plane) :
    stressDivergence (fun e => LensRotation.kernel a e R η) p =
      (LensKernel.mass R η)⁻¹ •
        (transport (LensRotation.vortexMinus a R η) (LensRotation.vortexPlus a R η) p +
          transport (LensRotation.vortexPlus a R η) (LensRotation.vortexMinus a R η) p) := by
  have he : (fun e => LensRotation.kernel a e R η) =
      fun e q => (LensKernel.mass R η)⁻¹ *
        mixedStress (LensRotation.vortexMinus a R η) (LensRotation.vortexPlus a R η) e q := by
    funext e q
    rw [LensRotation.kernel_from_vortices]
    simp only [mixedStress, div_eq_mul_inv, mul_comm]
  rw [he, stressDivergence_const_mul
    (mixedStress_contDiff (vortexMinus_contDiff a R η) (vortexPlus_contDiff a R η)),
    mixedStress_vortices]

/-- Under the genuine no-cross-image margin, the actual periodic normalized
lens tensor has exactly the normalized mixed physical transport divergence. -/
theorem periodicKernel_stressDivergence_eq_transport (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (η : ℝ)
    (hsmall : 2 * packetRadius a R η < L) (p : Plane) :
    stressDivergence (fun e => TorusConcentration.periodicKernel a L e R η) p =
      (LensKernel.mass R η)⁻¹ •
        (transport (periodicVortexMinus a L R η) (periodicVortexPlus a L R η) p +
          transport (periodicVortexPlus a L R η) (periodicVortexMinus a L R η) p) := by
  have he : (fun e => TorusConcentration.periodicKernel a L e R η) =
      fun e q => (LensKernel.mass R η)⁻¹ *
        mixedStress (periodicVortexMinus a L R η) (periodicVortexPlus a L R η) e q := by
    funext e q
    rw [periodicKernel_eq_mixed_periodicVortices a hL hR e η hsmall]
    simp only [mixedStress, div_eq_mul_inv, mul_comm]
  rw [he, stressDivergence_const_mul
    (mixedStress_contDiff (periodicVortexMinus_contDiff a hL hR η)
      (periodicVortexPlus_contDiff a hL hR η)), mixedStress_periodicVortices a hL hR η]

theorem periodicKernel_stressDivergence_eq_transport_uniform (a : Circle) {L R η : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hη : 0 < η) (hηR : η < R / 4)
    (hsmall : 2 * ((1 + ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖) * R) < L)
    (p : Plane) :
    stressDivergence (fun e => TorusConcentration.periodicKernel a L e R η) p =
      (LensKernel.mass R η)⁻¹ •
        (transport (periodicVortexMinus a L R η) (periodicVortexPlus a L R η) p +
          transport (periodicVortexPlus a L R η) (periodicVortexMinus a L R η) p) :=
  periodicKernel_stressDivergence_eq_transport a hL hR η
    ((mul_le_mul_of_nonneg_left (packetRadius_le_uniform a hR hη hηR) (by norm_num)).trans_lt hsmall) p

end FlowAnalysis.VortexTransport
