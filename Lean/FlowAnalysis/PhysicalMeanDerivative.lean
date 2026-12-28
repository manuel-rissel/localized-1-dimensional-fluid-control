module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalMean

@[expose] public section

/-!
# Differentiating the actual spatial mean without losing a spatial derivative

The derivative is obtained by differentiating the genuine unit-cell integral.
The integral of transport by a periodic divergence-free vector field vanishes
by a genuine product rule and the already proved periodic divergence theorem.
Consequently the mean-defect derivative contains the zeroth-order term
`D U * Y`, not the differentiated transported field `D Y * U`.
-/

noncomputable section

namespace FlowAnalysis.PhysicalMeanDerivative

open Set MeasureTheory Filter Periodization PhysicalStress CoreTransportSobolev
open GlobalBackgroundEvolution PhysicalMean
open scoped Topology

abbrev Plane := ℝ × ℝ

theorem timeDerivative_joint_contDiff (Y : ℝ → Plane → Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (timeDerivative Y)) := by
  exact (ContinuousLinearMap.apply ℝ Plane ((1, 0) : ℝ × Plane)).contDiff.comp
    (hY.fderiv_right (by simp))

/-- Differentiation of the actual cell Bochner integral. Compactness provides
the local integrable dominating function; no derivative identity is assumed. -/
theorem physicalMean_hasDerivAt (Y : ℝ → Plane → Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y)) (t : ℝ) :
    HasDerivAt (fun s => physicalMean (Y s)) (physicalMean (timeDerivative Y t)) t := by
  let K : Set (ℝ × Plane) := Metric.closedBall t 1 ×ˢ cell 1
  have hK : IsCompact K := (isCompact_closedBall t 1).prod (isCompact_cell 1)
  have hD := (timeDerivative_joint_contDiff Y hY).continuous
  obtain ⟨C, hC⟩ := (hK.image hD).isBounded.exists_norm_le
  have hmem : ∀ᵐ p ∂volume.restrict (cell 1), p ∈ cell 1 :=
    ae_restrict_mem measurableSet_Icc
  have hb : ∀ᵐ p ∂volume.restrict (cell 1), ∀ s ∈ Metric.ball t 1,
      ‖timeDerivative Y s p‖ ≤ C := by
    filter_upwards [hmem] with p hp
    intro s hs
    exact hC _ ⟨(s, p), ⟨Metric.ball_subset_closedBall hs, hp⟩, rfl⟩
  have hr := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (cell 1)) (F := Y) (F' := timeDerivative Y)
    (bound := fun _ => C) (x₀ := t) (s := Metric.ball t 1)
    (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall (fun s => (slice_contDiff Y hY s).continuous.aestronglyMeasurable))
    (continuous_integrable _ (slice_contDiff Y hY t).continuous)
    (timeDerivative_contDiff Y hY t).continuous.aestronglyMeasurable hb
    (continuous_const.continuousOn.integrableOn_compact (isCompact_cell 1))
    (Eventually.of_forall (fun p s _ => hasDerivAt_timeDerivative Y hY s p))
  exact hr.2

def scalarFlux (f : Plane → ℝ) (U : Plane → Plane) (p : Plane) : Plane := f p • U p

theorem scalarFlux_divergence {f : Plane → ℝ} {U : Plane → Plane} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hU : DifferentiableAt ℝ U p) :
    divergence (scalarFlux f U) p =
      fderiv ℝ f p (U p) + f p * divergence U p := by
  change directional (fun q => f q * (U q).1) (1, 0) p +
    directional (fun q => f q * (U q).2) (0, 1) p = _
  rw [directional_mul hf hU.fst, directional_mul hf hU.snd,
    clm_apply_coordinates (fderiv ℝ f p) (U p)]
  simp only [smul_eq_mul, divergence, directional]
  ring

theorem scalar_transport_integral_zero (U : Plane → Plane) (f : Plane → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hUp : ∀ p k, U (p + shift 1 k) = U p)
    (hfp : ∀ p k, f (p + shift 1 k) = f p)
    (hdiv : ∀ p, divergence U p = 0) :
    (∫ p in cell 1, fderiv ℝ f p (U p)) = 0 := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (scalarFlux f U) := hf.smul hU
  have hp : ∀ p k, scalarFlux f U (p + shift 1 k) = scalarFlux f U p := by
    intro p k
    simp only [scalarFlux, hUp, hfp]
  have hz := PhysicalEnergy.divergence_integral_zero (scalarFlux f U) hs hp
  have heq : divergence (scalarFlux f U) = fun p => fderiv ℝ f p (U p) := by
    funext p
    rw [scalarFlux_divergence (hf.differentiable (by simp) p)
      (hU.differentiable (by simp) p), hdiv p, mul_zero, add_zero]
  rw [heq] at hz
  exact hz

/-- The transported field need not be divergence-free. The only divergence
condition belongs to the transporting velocity. -/
theorem physicalMean_transport_zero (U Y : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hUp : ∀ p k, U (p + shift 1 k) = U p)
    (hYp : ∀ p k, Y (p + shift 1 k) = Y p)
    (hdiv : ∀ p, divergence U p = 0) : physicalMean (transport U Y) = 0 := by
  apply Prod.ext
  · rw [physicalMean_fst _ (transport_contDiff hU hY).continuous]
    have hz := scalar_transport_integral_zero U (fun p => (Y p).1) hU hY.fst hUp
      (fun p k => congrArg Prod.fst (hYp p k)) hdiv
    have heq : (fun p => fderiv ℝ (fun q => (Y q).1) p (U p)) =
        fun p => (transport U Y p).1 := by
      funext p
      rw [fderiv.fst (hY.differentiable (by simp) p)]
      rfl
    rw [heq] at hz
    exact hz
  · rw [physicalMean_snd _ (transport_contDiff hU hY).continuous]
    have hz := scalar_transport_integral_zero U (fun p => (Y p).2) hU hY.snd hUp
      (fun p k => congrArg Prod.snd (hYp p k)) hdiv
    have heq : (fun p => fderiv ℝ (fun q => (Y q).2) p (U p)) =
        fun p => (transport U Y p).2 := by
      funext p
      rw [fderiv.snd (hY.differentiable (by simp) p)]
      rfl
    rw [heq] at hz
    exact hz

theorem defect_hasDerivAt (Y : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y)) (t : ℝ) :
    HasDerivAt (defect Y m) (-physicalMean (timeDerivative Y t)) t := by
  unfold defect
  simpa only [zero_sub] using (hasDerivAt_const t m).fun_sub (physicalMean_hasDerivAt Y hY t)

/-- Integrating the actual raw transport equation removes `D Y * U`.
Only multiplication of Y by the fixed smooth derivative of U remains. -/
theorem defect_deriv_eq (Y H U : ℝ → Plane → Plane) (m : Plane)
    (hY : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Y))
    (hH : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (H t))
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hYp : ∀ t p k, Y t (p + shift 1 k) = Y t p)
    (hUp : ∀ t p k, U t (p + shift 1 k) = U t p)
    (hdiv : ∀ t p, divergence (U t) p = 0)
    (heq : ∀ t p, deriv (fun s => Y s p) t + transport (U t) (Y t) p +
      transport (Y t) (U t) p = H t p) (t : ℝ) :
    deriv (defect Y m) t = -physicalMean (H t) + physicalMean (transport (Y t) (U t)) := by
  rw [(defect_hasDerivAt Y m hY t).deriv]
  have he : timeDerivative Y t = fun p =>
      H t p - transport (U t) (Y t) p - transport (Y t) (U t) p := by
    funext p
    rw [timeDerivative_eq_deriv Y hY t p]
    have hh := heq t p
    calc
      _ = H t p - transport (Y t) (U t) p - transport (U t) (Y t) p :=
        eq_sub_of_add_eq (eq_sub_of_add_eq hh)
      _ = _ := by abel
  have hcY := (slice_contDiff Y hY t)
  rw [he, physicalMean_sub _ _ ((hH t).continuous.fun_sub
    (transport_contDiff (hU t) hcY).continuous) (transport_contDiff hcY (hU t)).continuous,
    physicalMean_sub _ _ (hH t).continuous (transport_contDiff (hU t) hcY).continuous,
    physicalMean_transport_zero _ _ (hU t) hcY (hUp t) (hYp t) (hdiv t)]
  abel

end FlowAnalysis.PhysicalMeanDerivative
