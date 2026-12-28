module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothHelmholtz
public import FlowAnalysis.PlanarSpacetimeCommutator

@[expose] public section

/-!
# The full linearized Euler vorticity identity

These are identities for actual Frechet derivatives on the physical plane.
The proof first polarizes the convection--gradient--curl formula, retaining
both convection terms.  Taking the curl then gives the two scalar transport
terms and, before solenoidality is imposed, both divergence defects.

The physical projected operator is the constructed canonical
Helmholtz projection.  Its gradient correction has zero curl, and its actual
Sobolev realization is the existing full projected mixed convection.  No
passive transport equation or existence of an Euler solution is assumed.
-/

noncomputable section

namespace FlowAnalysis.LinearizedVorticity

open Set PhysicalStress PeriodicStationarity GlobalVectorCalculus
open Periodization CoreTransportSobolev SmoothHelmholtz TorusSobolev

abbrev Plane := ℝ × ℝ

/-- Scalar advection is the actual derivative in the velocity direction. -/
def scalarTransport (u : Plane → Plane) (f : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ f p (u p)

theorem scalarTransport_coordinates (u : Plane → Plane) (f : Plane → ℝ)
    (p : Plane) :
    scalarTransport u f p = (u p).1 * directional f (1, 0) p +
      (u p).2 * directional f (0, 1) p :=
  clm_apply_coordinates (fderiv ℝ f p) (u p)

theorem scalarTransport_contDiff {u : Plane → Plane} {f : Plane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (scalarTransport u f) :=
  (hf.fderiv_right (by simp)).clm_apply hu

theorem scalarTransport_periodic {u : Plane → Plane} {f : Plane → ℝ} {L : ℝ}
    (hu : ∀ p n, u (p + shift L n) = u p)
    (hf : ∀ p n, f (p + shift L n) = f p) (p : Plane) (n : Lattice) :
    scalarTransport u f (p + shift L n) = scalarTransport u f p := by
  unfold scalarTransport
  rw [hu, ← fderiv_comp_add_right]
  congr 2
  exact funext (fun q => hf q n)

/-- The Euclidean scalar product, without confusing it with the product norm. -/
def crossEnergy (u v : Plane → Plane) (p : Plane) : ℝ :=
  (u p).1 * (v p).1 + (u p).2 * (v p).2

theorem crossEnergy_contDiff {u v : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (crossEnergy u v) :=
  (hu.fst.mul hv.fst).add (hu.snd.mul hv.snd)

theorem crossEnergy_periodic {u v : Plane → Plane} {L : ℝ}
    (hu : ∀ p n, u (p + shift L n) = u p)
    (hv : ∀ p n, v (p + shift L n) = v p) (p : Plane) (n : Lattice) :
    crossEnergy u v (p + shift L n) = crossEnergy u v p := by
  simp only [crossEnergy, hu, hv]

theorem directional_crossEnergy {u v : Plane → Plane} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (d : Plane) :
    directional (crossEnergy u v) d p =
      (u p).1 * directional (fun q => (v q).1) d p +
      (v p).1 * directional (fun q => (u q).1) d p +
      ((u p).2 * directional (fun q => (v q).2) d p +
      (v p).2 * directional (fun q => (u q).2) d p) := by
  unfold crossEnergy
  rw [directional_add (hu.fst.fun_mul hv.fst) (hu.snd.fun_mul hv.snd),
    directional_mul hu.fst hv.fst, directional_mul hu.snd hv.snd]

/-- The polarization formula retains both parts of the full linearization. -/
theorem physicalMixed_eq_gradient_curl {u v : Plane → Plane} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    physicalMixed u v p = planarGradient (crossEnergy u v) p +
      planarCurl u p • quarterTurn (v p) + planarCurl v p • quarterTurn (u p) := by
  apply Prod.ext
  · simp only [physicalMixed, Prod.fst_add, transport_first hu, transport_first hv,
      planarGradient, Prod.smul_fst, smul_eq_mul, quarterTurn]
    change _ = directional (crossEnergy u v) (1, 0) p + _ + _
    rw [directional_crossEnergy hu hv]
    unfold planarCurl
    ring
  · simp only [physicalMixed, Prod.snd_add, transport_second hu, transport_second hv,
      planarGradient, Prod.smul_snd, smul_eq_mul, quarterTurn]
    change _ = directional (crossEnergy u v) (0, 1) p + _ + _
    rw [directional_crossEnergy hu hv]
    unfold planarCurl
    ring

theorem quarterTurn_contDiff {v : Plane → Plane}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => quarterTurn (v p)) :=
  hv.snd.neg.prodMk hv.fst

/-- The first-order product rule that turns the skew terms into advection. -/
theorem planarCurl_smul_quarterTurn {f : Plane → ℝ} {v : Plane → Plane} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hv : DifferentiableAt ℝ v p) :
    planarCurl (fun q => f q • quarterTurn (v q)) p =
      scalarTransport v f p + f p * divergence v p := by
  change directional (fun q => f q * (v q).1) (1, 0) p -
    directional (fun q => f q * (-(v q).2)) (0, 1) p = _
  have hvn : DifferentiableAt ℝ (fun q => -(v q).2) p := hv.snd.neg
  rw [directional_mul hf hv.fst, directional_mul hf hvn]
  have hn : directional (fun q => -(v q).2) (0, 1) p =
      -directional (fun q => (v q).2) (0, 1) p := by
    simp only [directional, fderiv_fun_neg, neg_apply]
  rw [hn, scalarTransport_coordinates]
  unfold divergence
  ring

/-- The complete curl formula, including the two divergence defects. -/
theorem planarCurl_physicalMixed {u v : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (p : Plane) :
    planarCurl (physicalMixed u v) p =
      scalarTransport u (planarCurl v) p + scalarTransport v (planarCurl u) p +
      planarCurl u p * divergence v p + planarCurl v p * divergence u p := by
  have hcu := planarCurl_contDiff hu
  have hcv := planarCurl_contDiff hv
  have hJu := quarterTurn_contDiff hu
  have hJv := quarterTurn_contDiff hv
  have heq : physicalMixed u v = fun q => planarGradient (crossEnergy u v) q +
      planarCurl u q • quarterTurn (v q) + planarCurl v q • quarterTurn (u q) :=
    funext fun q => physicalMixed_eq_gradient_curl
      (hu.differentiable (by simp) q) (hv.differentiable (by simp) q)
  rw [heq, planarCurl_add
    ((planarGradient_contDiff (crossEnergy_contDiff hu hv)).add (hcu.fun_smul hJv))
    (hcv.fun_smul hJu),
    planarCurl_add (planarGradient_contDiff (crossEnergy_contDiff hu hv)) (hcu.fun_smul hJv),
    planarCurl_gradient (crossEnergy_contDiff hu hv),
    planarCurl_smul_quarterTurn (hcu.differentiable (by simp) p)
      (hv.differentiable (by simp) p),
    planarCurl_smul_quarterTurn (hcv.differentiable (by simp) p)
      (hu.differentiable (by simp) p)]
  ring

/-- Vorticity of the full linearization around two solenoidal fields. -/
theorem planarCurl_physicalMixed_of_solenoidal {u v : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hdu : ∀ p, divergence u p = 0) (hdv : ∀ p, divergence v p = 0) (p : Plane) :
    planarCurl (physicalMixed u v) p =
      scalarTransport u (planarCurl v) p + scalarTransport v (planarCurl u) p := by
  rw [planarCurl_physicalMixed hu hv, hdu, hdv]
  simp

/-- The actual canonical Leray projection preserves physical vorticity. -/
theorem planarCurl_smoothLerayPhysical (H : Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p) :
    planarCurl (smoothLerayPhysical H hH hp) = planarCurl H :=
  planarCurl_eq_of_gradient_decomposition hH (physicalPotential_contDiff H hH hp) rfl

/-- A smooth physical representative of the actual full projected operator. -/
def projectedMixedPhysical (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) : Plane → Plane :=
  smoothLerayPhysical (physicalMixed u v) (physicalMixed_contDiff hu hv)
    (physicalMixed_periodic hup hvp)

theorem projectedMixedPhysical_contDiff (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    ContDiff ℝ (⊤ : ℕ∞) (projectedMixedPhysical u v hu hv hup hvp) :=
  smoothLerayPhysical_contDiff _ _ _

theorem projectedMixedPhysical_periodic (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (p : Plane) (n : Lattice) :
    projectedMixedPhysical u v hu hv hup hvp (p + shift 1 n) =
      projectedMixedPhysical u v hu hv hup hvp p :=
  smoothLerayPhysical_periodic _ _ _ p n

theorem projectedMixedPhysical_divergence (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (p : Plane) :
    divergence (projectedMixedPhysical u v hu hv hup hvp) p = 0 :=
  smoothLerayPhysical_divergence _ _ _ p

/-- The physical representative realizes exactly the existing Sobolev operator. -/
theorem projectedMixedPhysical_planarSobolev (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    planarSobolev m (projectedMixedPhysical u v hu hv hup hvp)
      (projectedMixedPhysical_contDiff u v hu hv hup hvp)
      (projectedMixedPhysical_periodic u v hu hv hup hvp) =
      projectedMixed m u v hu hv hup hvp :=
  (projection_planarSobolev m (physicalMixed u v)
    (physicalMixed_contDiff hu hv) (physicalMixed_periodic hup hvp)).symm

/-- Applying Leray does not remove the vorticity-coupling term. -/
theorem planarCurl_projectedMixedPhysical (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdu : ∀ p, divergence u p = 0) (hdv : ∀ p, divergence v p = 0) (p : Plane) :
    planarCurl (projectedMixedPhysical u v hu hv hup hvp) p =
      scalarTransport u (planarCurl v) p + scalarTransport v (planarCurl u) p := by
  rw [projectedMixedPhysical, planarCurl_smoothLerayPhysical]
  exact planarCurl_physicalMixed_of_solenoidal hu hv hdu hdv p

end FlowAnalysis.LinearizedVorticity
