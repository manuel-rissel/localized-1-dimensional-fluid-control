module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearizedEulerReconstruction
public import FlowAnalysis.PeriodicForwardFlow

@[expose] public section

/-!
# The actual characteristic change of variables for linearized vorticity

The complete periodic flow is already constructed from the physical vector
field.  The chain rule below differentiates the actual composition with
that flow.  The converse uses its proved inverse, so the scalar equation
is recovered at every physical point.  Combining this with curl/div/mean
reconstruction gives the full projected linearized Euler equation from
the characteristic equation, for a given homogeneous evolution.
-/

noncomputable section

namespace FlowAnalysis.LinearizedVorticityCharacteristics

open Set PhysicalStress GlobalVectorCalculus GlobalBackgroundEvolution
open CoreTransportSobolev LinearizedVorticity LinearizedVorticityEvolution
open LinearizedEulerReconstruction CanonicalLinearizedProjection PhysicalMean
open PeriodicForwardFlow

abbrev Plane := ℝ × ℝ

/-- Chain rule along the genuinely constructed autonomous flow. -/
theorem scalar_hasDerivAt_along_flow (U : Field) (f : ℝ → Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => f s (flow U s x))
      (deriv (fun s => f s (flow U t x)) t +
        scalarTransport U.value (f t) (flow U t x)) t := by
  have hF := hf.differentiable (by simp) (t, flow U t x)
  have hd := hF.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (flow_hasDerivAt U t x))
  have hdt := hF.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (flow U t x)))
  have ht : deriv (fun s => f s (flow U t x)) t =
      fderiv ℝ (Function.uncurry f) (t, flow U t x) (1, 0) := hdt.deriv
  have hs := PlanarSpacetimeCommutator.fderiv_slice_apply (Function.uncurry f) hF
    (U.value (flow U t x))
  have he : fderiv ℝ (Function.uncurry f) (t, flow U t x)
      (1, U.value (flow U t x)) = deriv (fun s => f s (flow U t x)) t +
        scalarTransport U.value (f t) (flow U t x) := by
    rw [show ((1 : ℝ), U.value (flow U t x)) =
      (1, (0 : Plane)) + (0, U.value (flow U t x)) by simp, map_add, ← ht, ← hs]
    rfl
  change HasDerivAt (fun s => f s (flow U s x))
    (fderiv ℝ (Function.uncurry f) (t, flow U t x) (1, U.value (flow U t x))) t at hd
  rwa [he] at hd

/-- Scalar transport and the actual characteristic derivative are equivalent;
surjectivity is supplied by the inverse flow, rather than assumed. -/
theorem scalar_equation_iff_characteristics (U : Field) (f : ℝ → Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (g : ℝ → Plane → ℝ) :
    (∀ t x, deriv (fun s => f s x) t + scalarTransport U.value (f t) x = g t x) ↔
      ∀ t x, HasDerivAt (fun s => f s (flow U s x)) (g t (flow U t x)) t := by
  constructor
  · intro he t x
    have hd := scalar_hasDerivAt_along_flow U f hf t x
    rwa [he t (flow U t x)] at hd
  · intro he t x
    have hd := (scalar_hasDerivAt_along_flow U f hf t (flow U (-t) x)).unique
      (he t (flow U (-t) x))
    simpa only [flow_neg_right] using hd

/-- The second vorticity term is retained by the characteristic reduction. -/
theorem vorticity_equation_iff_characteristics (U : Field) (Z : Family) :
    (∀ t x, deriv (fun s => vorticity Z.value s x) t +
      scalarTransport U.value (vorticity Z.value t) x +
      scalarTransport (Z.value t) (planarCurl U.value) x = 0) ↔
      ∀ t x, HasDerivAt (fun s => vorticity Z.value s (flow U s x))
        (-scalarTransport (Z.value t) (planarCurl U.value) (flow U t x)) t := by
  have h := scalar_equation_iff_characteristics U (vorticity Z.value)
    (vorticity_joint_contDiff Z.value Z.smooth)
    (fun t x => -scalarTransport (Z.value t) (planarCurl U.value) x)
  simpa only [eq_neg_iff_add_eq_zero] using h

/-- The autonomous background as a family with only input smoothness and periodicity. -/
def autonomousFamily (U : Field) : Family where
  value := fun _ => U.value
  smooth := U.smooth.comp contDiff_snd
  periodic := fun _ => U.periodic

/-- A genuine characteristic vorticity equation reconstructs the full
homogeneous projected equation, including its correct velocity zero mode. -/
theorem hasDerivAt_full_equation_of_characteristics (U : Field) (Z : Family)
    (hUdiv : ∀ x, divergence U.value x = 0)
    (hZdiv : ∀ t x, divergence (Z.value t) x = 0)
    (c : Plane) (hm : ∀ t, physicalMean (Z.value t) = c)
    (hchar : ∀ t x, HasDerivAt (fun s => vorticity Z.value s (flow U s x))
      (-scalarTransport (Z.value t) (planarCurl U.value) (flow U t x)) t)
    (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s => planarSobolev m (Z.value s) (Z.slice_smooth s) (Z.periodic s))
      (-projectedMixed m U.value (Z.value t) U.smooth (Z.slice_smooth t)
        U.periodic (Z.periodic t)) t :=
  hasDerivAt_of_vorticity (autonomousFamily U) Z (fun _ => hUdiv) hZdiv c hm
    ((vorticity_equation_iff_characteristics U Z).mpr hchar) m t

end FlowAnalysis.LinearizedVorticityCharacteristics
