module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicSourceLift
public import FlowAnalysis.GreenLerayProjection

@[expose] public section

/-!
# Jointly smooth Helmholtz correction of parameter-dependent periodic fields

Every periodic field is lifted with the one fixed compact partition weight.
The divergence of this lift has common compact support.  The parametric
convolution theorem applies to the actual locally integrable Green kernel,
so its convolution potential is jointly smooth without a regularity premise
on the solution of the Poisson equation.  The resulting smooth field is
identified with the full Leray projection in each natural Sobolev order.
-/

noncomputable section

namespace FlowAnalysis.ParametricHelmholtz

open Set MeasureTheory Periodization PeriodicVortices LocalCoreTransport
open PeriodicSourceLift PhysicalStress GlobalVectorCalculus GlobalBackgroundForces
open PeriodicStationarity
open ScalarConvolution PeriodicGreenFunction CoreTransportSobolev TorusSobolev

abbrev Plane := ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem spatialDerivative_joint_contDiff {F : E → Plane → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) (d : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : E × Plane => fderiv ℝ (F q.1) q.2 d) := by
  have he : (fun q : E × Plane => fderiv ℝ (F q.1) q.2 d) =
      fun q => fderiv ℝ (Function.uncurry F) q (0, d) := by
    funext q
    have hd := ((hF.differentiable (by simp) q).hasFDerivAt).comp q.2
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A d) hd.fderiv
  rw [he]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0, d) : E × Plane)).contDiff.comp
    (hF.fderiv_right (by simp))

theorem divergence_joint_contDiff {H : E → Plane → Plane}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : E × Plane => divergence (H q.1) q.2) :=
  (spatialDerivative_joint_contDiff (F := fun a p => (H a p).1) hH.fst (1, 0)).add
    (spatialDerivative_joint_contDiff (F := fun a p => (H a p).2) hH.snd (0, 1))

theorem planarGradient_joint_contDiff {F : E → Plane → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : E × Plane => planarGradient (F q.1) q.2) :=
  (spatialDerivative_joint_contDiff hF (1, 0)).prodMk
    (spatialDerivative_joint_contDiff hF (0, 1))

/-- A parameter family has one common compact spatial support.  Its
convolution with an actual locally integrable singular kernel is jointly
smooth in parameters and observation point. -/
theorem convolve_joint_contDiff {K : Plane → ℝ} (hK : LocallyIntegrable K)
    {f : E → Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    {S : Set Plane} (hS : IsCompact S) (hs : ∀ a, tsupport (f a) ⊆ S) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : E × Plane => convolve K (f q.1) q.2) := by
  have h := contDiffOn_convolution_right_with_param (ContinuousLinearMap.mul ℝ ℝ)
    (f := K) (g := f) (s := univ) isOpen_univ hS
    (fun a x _ hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hs a ht)))
    hK (hf.contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (univ ×ˢ univ))
  simpa only [univ_prod_univ, contDiffOn_univ, convolve,
    convolution, ContinuousLinearMap.mul_apply'] using h

def potential (H : E → Plane → Plane) (a : E) : Plane → ℝ :=
  GreenLerayProjection.projectionPotential (liftVector (H a))

/-- Joint regularity of the actual Poisson solution is obtained from the
Green function and a manufactured common compact support. -/
theorem potential_joint_contDiff {H : E → Plane → Plane}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (potential H)) := by
  apply contDiff_const.mul
  apply convolve_joint_contDiff potential_locallyIntegrable
    (f := fun a => divergence (liftVector (H a)))
    (divergence_joint_contDiff (H := fun a => liftVector (H a)) (liftVector_joint_contDiff hH))
    partitionWeight_hasCompactSupport
  intro a
  exact (divergence_tsupport_subset _).trans (liftVector_tsupport_subset (H a))

theorem potential_contDiff {H : E → Plane → Plane}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (a : E) :
    ContDiff ℝ (⊤ : ℕ∞) (potential H a) :=
  (potential_joint_contDiff hH).comp (contDiff_const.prodMk contDiff_id)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem potential_periodic (H : E → Plane → Plane) (a : E) (p : Plane) (n : Lattice) :
    potential H a (p + shift 1 n) = potential H a p :=
  GreenLerayProjection.projectionPotential_periodic _ p n

theorem potential_laplacian {H : E → Plane → Plane}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hp : ∀ a p n, H a (p + shift 1 n) = H a p) (a : E) (p : Plane) :
    PlanarHarmonic.coordinateLaplacian (potential H a) p = -divergence (H a) p := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (H a) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  have hd := GreenLerayProjection.divergence_periodized (liftVector (H a))
    (liftVector_contDiff hs) (liftVector_hasCompactSupport _) p
  rw [periodize_liftVector _ (hp a)] at hd
  exact (GreenLerayProjection.projectionPotential_laplacian _
    (liftVector_contDiff hs) (liftVector_hasCompactSupport _) p).trans (congrArg Neg.neg hd.symm)

def projected (H : E → Plane → Plane) (a : E) (p : Plane) : Plane :=
  H a p + planarGradient (potential H a) p

theorem projected_joint_contDiff {H : E → Plane → Plane}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (projected H)) :=
  hH.add (planarGradient_joint_contDiff (potential_joint_contDiff hH))

theorem projected_contDiff {H : E → Plane → Plane}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (a : E) :
    ContDiff ℝ (⊤ : ℕ∞) (projected H a) :=
  (projected_joint_contDiff hH).comp (contDiff_const.prodMk contDiff_id)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem projected_eq_green (H : E → Plane → Plane)
    (hp : ∀ a p n, H a (p + shift 1 n) = H a p) (a : E) :
    projected H a = GreenLerayProjection.projectedField (liftVector (H a)) := by
  funext p
  simp only [projected, GreenLerayProjection.projectedField, periodize_liftVector _ (hp a)]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem projected_periodic (H : E → Plane →Plane)
    (hp : ∀ a p n, H a (p + shift 1 n) = H a p) (a : E) (p : Plane) (n : Lattice) :
    projected H a (p + shift 1 n) = projected H a p := by
  rw [projected_eq_green H hp a]
  exact GreenLerayProjection.projectedField_periodic _ p n

theorem projected_divergence {H : E → Plane → Plane}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hp : ∀ a p n, H a (p + shift 1 n) = H a p) (a : E) (p : Plane) :
    divergence (projected H a) p = 0 := by
  rw [projected_eq_green H hp a]
  exact GreenLerayProjection.projectedField_divergence _
    (liftVector_contDiff (hH.comp (contDiff_const.prodMk contDiff_id)))
    (liftVector_hasCompactSupport _) p

/-- The jointly smooth constructed representative is the actual full
Leray projection.  No parameter regularity of that projection was assumed. -/
theorem projection_planarSobolev {H : E → Plane → Plane}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (hp : ∀ a p n, H a (p + shift 1 n) = H a p) (m : ℕ) (a : E) :
    projection (m : ℝ) (planarSobolev m (H a)
      (hH.comp (contDiff_const.prodMk contDiff_id)) (hp a)) =
      planarSobolev m (projected H a) (projected_contDiff hH a) (projected_periodic H hp a) :=
  projection_eq_of_gradient_decomposition m _ _ (potential H a)
    (projected_contDiff hH a) (hH.comp (contDiff_const.prodMk contDiff_id))
    (potential_contDiff hH a) (projected_periodic H hp a) (hp a)
    (potential_periodic H a) (projected_divergence hH hp a) rfl

end FlowAnalysis.ParametricHelmholtz
