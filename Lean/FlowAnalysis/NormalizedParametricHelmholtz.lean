module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ParametricHelmholtz
public import FlowAnalysis.RealPoissonUniqueness

@[expose] public section

/-!
# Joint smoothness of the canonical zero-mean Helmholtz potential

The Green-convolution potential is normalized by its actual Haar mean.
Normalization leaves its gradient unchanged.  Real periodic Poisson
uniqueness identifies it with the independently constructed Fourier
Helmholtz potential.  Hence the canonical potential and full projected
field are jointly smooth in every finite-dimensional parameter family.
-/

noncomputable section

namespace FlowAnalysis.NormalizedParametricHelmholtz

open Set MeasureTheory Periodization TorusFourier TorusSmooth LocalTorusForcing
open PeriodicStationarity GlobalBackgroundForces PhysicalStress
open RealPeriodicPoisson ParametricHaarMean RealPoissonUniqueness PlanarHarmonic

abbrev Plane := ℝ × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def potentialMean (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (a : E) : ℝ :=
  realMean (ParametricHelmholtz.potential H a)
    (ParametricHelmholtz.potential_contDiff hH a) (ParametricHelmholtz.potential_periodic H a)

theorem potentialMean_contDiff (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (potentialMean H hH) :=
  realMean_contDiff (ParametricHelmholtz.potential H)
    (ParametricHelmholtz.potential_joint_contDiff hH) (ParametricHelmholtz.potential_periodic H)

def normalizedPotential (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (a : E) (p : Plane) : ℝ :=
  ParametricHelmholtz.potential H a p - potentialMean H hH a

theorem normalizedPotential_joint_contDiff (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (normalizedPotential H hH)) :=
  (ParametricHelmholtz.potential_joint_contDiff hH).sub
    ((potentialMean_contDiff H hH).comp contDiff_fst)

theorem normalizedPotential_contDiff (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (a : E) :
    ContDiff ℝ (⊤ : ℕ∞) (normalizedPotential H hH a) :=
  (normalizedPotential_joint_contDiff H hH).comp (contDiff_const.prodMk contDiff_id)

omit [FiniteDimensional ℝ E] in
theorem normalizedPotential_periodic (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (a : E) (p : Plane) (n : Lattice) :
    normalizedPotential H hH a (p + shift 1 n) = normalizedPotential H hH a p := by
  simp only [normalizedPotential, ParametricHelmholtz.potential_periodic]

theorem normalizedPotential_mean_zero (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (a : E) :
    realMean (normalizedPotential H hH a) (normalizedPotential_contDiff H hH a)
      (normalizedPotential_periodic H hH a) = 0 := by
  have he := realMean_sub_const (ParametricHelmholtz.potential H a)
    (ParametricHelmholtz.potential_contDiff hH a) (ParametricHelmholtz.potential_periodic H a)
    (potentialMean H hH a)
  change realMean (fun p => ParametricHelmholtz.potential H a p - potentialMean H hH a)
    _ _ = 0
  simpa only [potentialMean, sub_self] using he

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem planarGradient_sub_const {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) :
    planarGradient (fun p => f p - c) = planarGradient f := by
  funext p
  have hd : fderiv ℝ (fun q => f q - c) p = fderiv ℝ f p := by
    rw [fderiv_fun_sub (hf.differentiable (by simp) p) (differentiableAt_const c)]
    simp
  simp only [planarGradient, hd]

omit [FiniteDimensional ℝ E] in
theorem normalizedPotential_gradient (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (a : E) :
    planarGradient (normalizedPotential H hH a) =
      planarGradient (ParametricHelmholtz.potential H a) :=
  planarGradient_sub_const (ParametricHelmholtz.potential_contDiff hH a) _

theorem normalizedPotential_laplacian (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hp : ∀ a p n, H a (p + shift 1 n) = H a p) (a : E) (p : Plane) :
    coordinateLaplacian (normalizedPotential H hH a) p = -divergence (H a) p := by
  rw [← GreenLerayProjection.divergence_gradient_eq_coordinateLaplacian _
    (normalizedPotential_contDiff H hH a), normalizedPotential_gradient,
    GreenLerayProjection.divergence_gradient_eq_coordinateLaplacian _
      (ParametricHelmholtz.potential_contDiff hH a)]
  exact ParametricHelmholtz.potential_laplacian hH hp a p

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem canonical_physicalPotential_mean_zero (H : Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hp : ∀ p n, H (p + shift 1 n) = H p) :
    realMean (SmoothHelmholtz.physicalPotential H hH hp)
      (SmoothHelmholtz.physicalPotential_contDiff H hH hp)
      (SmoothHelmholtz.physicalPotential_periodic H hH hp) = 0 := by
  have he : (fun q : Torus => ((ofRealPeriodic (SmoothHelmholtz.physicalPotential H hH hp)
      (SmoothHelmholtz.physicalPotential_contDiff H hH hp)
      (SmoothHelmholtz.physicalPotential_periodic H hH hp)).val q).re) =
      fun q : Torus => ((SmoothHelmholtz.helmholtzPotential
        (SobolevLens.ofPeriodicPlanar H hH hp)).val q).re := by
    funext q
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    rfl
  unfold realMean
  rw [he]
  exact SmoothHelmholtz.physicalPotential_mean_zero H hH hp

/-- Uniqueness connects the constructed jointly smooth Green solution to
the pre-existing canonical Fourier potential, including its zero mean. -/
theorem normalizedPotential_eq_canonical (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hp : ∀ a p n, H a (p + shift 1 n) = H a p) (a : E) :
    normalizedPotential H hH a = SmoothHelmholtz.physicalPotential (H a)
      (hH.comp (contDiff_const.prodMk contDiff_id)) (hp a) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (H a) := hH.comp (contDiff_const.prodMk contDiff_id)
  apply eq_of_mean_zero_negativeLaplacian _ _ (normalizedPotential_contDiff H hH a)
    (SmoothHelmholtz.physicalPotential_contDiff _ hs (hp a))
    (normalizedPotential_periodic H hH a) (SmoothHelmholtz.physicalPotential_periodic _ hs (hp a))
    (normalizedPotential_mean_zero H hH a) (canonical_physicalPotential_mean_zero _ hs (hp a))
  funext p
  rw [scalarNegativeLaplacian_eq_neg_coordinate _ (normalizedPotential_contDiff H hH a),
    normalizedPotential_laplacian H hH hp, neg_neg,
    SmoothHelmholtz.physicalPotential_equation]

/-- Actual joint smoothness of the canonical zero-mean potential is a
conclusion; only joint smoothness and periodicity of the input are hypotheses. -/
theorem canonical_physicalPotential_joint_contDiff (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hp : ∀ a p n, H a (p + shift 1 n) = H a p) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : E × Plane =>
      SmoothHelmholtz.physicalPotential (H q.1)
        (hH.comp (contDiff_const.prodMk contDiff_id)) (hp q.1) q.2) := by
  have he : (fun q : E × Plane => SmoothHelmholtz.physicalPotential (H q.1)
      (hH.comp (contDiff_const.prodMk contDiff_id)) (hp q.1) q.2) =
      Function.uncurry (normalizedPotential H hH) := by
    funext q
    exact congrFun (normalizedPotential_eq_canonical H hH hp q.1).symm q.2
  rw [he]
  exact normalizedPotential_joint_contDiff H hH

theorem canonical_smoothLerayPhysical_joint_contDiff (H : E → Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hp : ∀ a p n, H a (p + shift 1 n) = H a p) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : E × Plane =>
      SmoothHelmholtz.smoothLerayPhysical (H q.1)
        (hH.comp (contDiff_const.prodMk contDiff_id)) (hp q.1) q.2) :=
  hH.add (ParametricHelmholtz.planarGradient_joint_contDiff
    (F := fun a => SmoothHelmholtz.physicalPotential (H a)
      (hH.comp (contDiff_const.prodMk contDiff_id)) (hp a))
    (canonical_physicalPotential_joint_contDiff H hH hp))

end FlowAnalysis.NormalizedParametricHelmholtz
