module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicFlowTorus
public import FlowAnalysis.GlobalBackgroundEvolution
public import FlowAnalysis.SobolevBochner

@[expose] public section

/-!
# Smooth periodic physical families in the actual Sobolev topology

Joint physical smoothness implies continuity in every genuine integer Sobolev
norm.  Actual coordinate derivatives descend to continuous quotient functions,
and compactness of the torus turns joint continuity into uniform convergence.
The existing physical-to-Fourier energy estimate then gives Sobolev continuity.

For time-dependent fields, the pointwise physical fundamental theorem of
calculus identifies a continuous-function-valued integral, then its actual
Sobolev-valued integral.  Banach-space FTC proves the genuine H^m derivative.
No time differentiability in a function-space norm is supplied as a premise.
-/

noncomputable section

namespace FlowAnalysis.SmoothSobolevFamily

open Set Filter MeasureTheory Periodization LocalTorusForcing TorusFourier FourierLeray TorusSobolev
open TorusSmooth SmoothSobolev SobolevLens CoreTransportSobolev SobolevBochner
open GlobalBackgroundEvolution Concentration
open scoped Topology

abbrev Plane := ℝ × ℝ

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The spatial directional derivative is the actual joint derivative
evaluated on the spatial inclusion, so its parameter regularity is proved. -/
theorem spatialDirectional_joint_contDiff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : P → Plane → V}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) (d : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => fderiv ℝ (F q.1) q.2 d) := by
  have he : (fun q : P × Plane => fderiv ℝ (F q.1) q.2 d) =
      fun q => fderiv ℝ (Function.uncurry F) q (0, d) := by
    funext q
    have hd := ((hF.differentiable (by simp) q).hasFDerivAt).comp q.2
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))
    exact congrArg (fun A : Plane →L[ℝ] V => A d) hd.fderiv
  rw [he]
  exact (ContinuousLinearMap.apply ℝ V ((0, d) : P × Plane)).contDiff.comp
    (hF.fderiv_right (by simp))

theorem derivativeWord_joint_contDiff (F : P → SmoothScalar)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × Plane => pullback (F q.1).val q.2))
    (js : List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : P × Plane => pullback (derivativeWord (F q.1) js).val q.2) := by
  induction js generalizing F with
  | nil => exact hF
  | cons j js ih =>
      exact ih (fun a => derivative (F a) j)
        (spatialDirectional_joint_contDiff
          (F := fun a p => pullback (F a).val p) hF (DistributionAffine2D.coordinateDirection j))

omit [NormedSpace ℝ P] in
/-- The actual quotient family is continuous in the uniform norm. -/
theorem continuous_scalarFamily (F : P → SmoothScalar)
    (hF : Continuous (fun q : P × Plane => pullback (F q.1).val q.2)) :
    Continuous (fun a => (F a).val) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hq : IsOpenQuotientMap (Prod.map (id : P → P) toTorus) :=
    (Homeomorph.refl P).isOpenQuotientMap.prodMap
      PeriodicFlowTorus.toTorus_isOpenQuotientMap
  exact hq.continuous_comp_iff.mp hF

/-- Joint smoothness of the physical pullbacks gives actual H^m continuity.
The finitely many physical derivative words used in the Fourier estimate
converge uniformly on the entire covering plane by quotient compactness. -/
theorem continuous_ofSmoothVector (m : ℕ) (F : P → SmoothVector)
    (hF : ∀ i, ContDiff ℝ (⊤ : ℕ∞)
      (fun q : P × Plane => pullback (F q.1 i).val q.2)) :
    Continuous (fun a => ofSmoothVector m (F a)) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  apply tendsto_ofSmoothVector_of_coordinate_derivatives m F (F a₀)
  intro a i
  have hc := continuous_scalarFamily
    (fun p => derivativeWord (F p i) (coordinateIndices m a))
    (derivativeWord_joint_contDiff (fun p => F p i) (hF i) _).continuous
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (hc.tendsto a₀) univ isCompact_univ
  have h := (tendstoUniformlyOn_univ.mp hu).comp toTorus
  change TendstoUniformly
    (fun p => pullback (derivativeWord (F p i) (coordinateIndices m a)).val)
    (pullback (derivativeWord (F a₀ i) (coordinateIndices m a)).val) (𝓝 a₀) at h
  simpa only [derivativeWord_pullback, coordinateIndices_map] using h

theorem continuous_planarSobolev (m : ℕ) (F : P → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ a p k, F a (p + shift 1 k) = F a p) :
    Continuous (fun a => planarSobolev m (F a)
      (hF.comp (contDiff_const.prodMk contDiff_id)) (hp a)) := by
  apply continuous_ofSmoothVector
  intro i
  fin_cases i
  · exact Complex.ofRealCLM.contDiff.comp hF.fst
  · exact Complex.ofRealCLM.contDiff.comp hF.snd

/-- The same physical field, represented in the actual uniform-norm space. -/
def continuousField (F : P → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ a p k, F a (p + shift 1 k) = F a p) (a : P) : C(Torus, Coefficient) :=
  vectorContinuous (ofPeriodicPlanar (F a)
    (hF.comp (contDiff_const.prodMk contDiff_id)) (hp a))

theorem continuousField_toTorus (F : P → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ a p k, F a (p + shift 1 k) = F a p) (a : P) (x : Plane) :
    continuousField F hF hp a (toTorus x) = planarComplexify (F a x) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem continuous_continuousField (F : P → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ a p k, F a (p + shift 1 k) = F a p) :
    Continuous (continuousField F hF hp) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hq : IsOpenQuotientMap (Prod.map (id : P → P) toTorus) :=
    (Homeomorph.refl P).isOpenQuotientMap.prodMap
      PeriodicFlowTorus.toTorus_isOpenQuotientMap
  apply hq.continuous_comp_iff.mp
  change Continuous (fun q : P × Plane => continuousField F hF hp q.1 (toTorus q.2))
  simp_rw [continuousField_toTorus]
  exact planarComplexify.continuous.comp hF.continuous

theorem timeDerivative_joint_contDiff (F : ℝ → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (timeDerivative F)) :=
  (ContinuousLinearMap.apply ℝ Plane ((1, 0) : ℝ × Plane)).contDiff.comp
    (hF.fderiv_right (by simp))

theorem continuousField_hasDerivAt_value (F : ℝ → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ t p k, F t (p + shift 1 k) = F t p) (t : ℝ) (q : Torus) :
    HasDerivAt (fun s => continuousField F hF hp s q)
      (continuousField (timeDerivative F) (timeDerivative_joint_contDiff F hF)
        (timeDerivative_periodic F hF hp) t q) t := by
  obtain ⟨x, rfl⟩ := toTorus_surjective q
  simp_rw [continuousField_toTorus]
  exact planarComplexify.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_timeDerivative F hF t x)

/-- Pointwise FTC gives the actual continuous-function-valued integral. -/
theorem integral_continuousField_timeDerivative (F : ℝ → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ t p k, F t (p + shift 1 k) = F t p) (a b : ℝ) :
    (∫ t in a..b, continuousField (timeDerivative F) (timeDerivative_joint_contDiff F hF)
      (timeDerivative_periodic F hF hp) t) =
      continuousField F hF hp b - continuousField F hF hp a := by
  have hc := continuous_continuousField (timeDerivative F)
    (timeDerivative_joint_contDiff F hF) (timeDerivative_periodic F hF hp)
  apply ContinuousMap.ext
  intro q
  change (ContinuousMap.evalCLM ℝ q)
    (∫ t in a..b, continuousField (timeDerivative F) (timeDerivative_joint_contDiff F hF)
      (timeDerivative_periodic F hF hp) t) = _
  rw [← (ContinuousMap.evalCLM ℝ q).intervalIntegral_comp_comm (hc.intervalIntegrable a b)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => continuousField_hasDerivAt_value F hF hp t q)
    (((ContinuousMap.evalCLM ℝ q).continuous.comp hc).intervalIntegrable a b)

/-- The physical FTC identity holds in the actual Fourier H^m space. -/
theorem integral_planarSobolev_timeDerivative (m : ℕ) (F : ℝ → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ t p k, F t (p + shift 1 k) = F t p) (a b : ℝ) :
    (∫ t in a..b, planarSobolev m (timeDerivative F t)
      (timeDerivative_contDiff F hF t) (timeDerivative_periodic F hF hp t)) =
      planarSobolev m (F b) (slice_contDiff F hF b) (hp b) -
      planarSobolev m (F a) (slice_contDiff F hF a) (hp a) := by
  let : CompleteSpace (Sobolev (m : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg m)
  have hD := timeDerivative_joint_contDiff F hF
  have hc := continuous_planarSobolev m (timeDerivative F) hD
    (timeDerivative_periodic F hF hp)
  have hcc := continuous_continuousField (timeDerivative F) hD
    (timeDerivative_periodic F hF hp)
  apply Subtype.ext
  change inclusion (m : ℝ) (Nat.cast_nonneg m)
    (∫ t in a..b, planarSobolev m (timeDerivative F t)
      (timeDerivative_contDiff F hF t) (timeDerivative_periodic F hF hp t)) = _
  rw [← (inclusion (m : ℝ) (Nat.cast_nonneg m)).intervalIntegral_comp_comm
    (hc.intervalIntegrable a b)]
  change (∫ t in a..b, continuousToL2
    (continuousField (timeDerivative F) hD (timeDerivative_periodic F hF hp) t)) = _
  rw [continuousToL2.intervalIntegral_comp_comm (hcc.intervalIntegrable a b),
    integral_continuousField_timeDerivative F hF hp a b, map_sub]
  rfl

/-- The genuine H^m time derivative is the Sobolev realization of the actual
physical partial time derivative.  Its only regularity input is joint C∞. -/
theorem hasDerivAt_planarSobolev (m : ℕ) (F : ℝ → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ t p k, F t (p + shift 1 k) = F t p) (t : ℝ) :
    HasDerivAt (fun s => planarSobolev m (F s) (slice_contDiff F hF s) (hp s))
      (planarSobolev m (timeDerivative F t) (timeDerivative_contDiff F hF t)
        (timeDerivative_periodic F hF hp t)) t := by
  let : CompleteSpace (Sobolev (m : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg m)
  have hc := continuous_planarSobolev m (timeDerivative F)
    (timeDerivative_joint_contDiff F hF) (timeDerivative_periodic F hF hp)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const
      (planarSobolev m (F 0) (slice_contDiff F hF 0) (hp 0))
  have he : (fun s : ℝ =>
      (∫ r in 0..s, planarSobolev m (timeDerivative F r)
        (timeDerivative_contDiff F hF r) (timeDerivative_periodic F hF hp r)) +
        planarSobolev m (F 0) (slice_contDiff F hF 0) (hp 0)) =
      fun s => planarSobolev m (F s) (slice_contDiff F hF s) (hp s) := by
    funext s
    rw [integral_planarSobolev_timeDerivative m F hF hp 0 s]
    exact sub_add_cancel _ _
  rw [he] at hd
  exact hd

theorem contDiff_order_planarSobolev (m n : ℕ) :
    ∀ (F : ℝ → Plane → Plane)
      (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
      (hp : ∀ t p k, F t (p + shift 1 k) = F t p),
      ContDiff ℝ n (fun s => planarSobolev m (F s) (slice_contDiff F hF s) (hp s)) := by
  induction n with
  | zero =>
      intro F hF hp
      exact contDiff_zero.mpr (continuous_planarSobolev m F hF hp)
  | succ n ih =>
      intro F hF hp
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hasDerivAt_planarSobolev m F hF hp t).differentiableAt,
        by simp, ?_⟩
      have he : deriv (fun s => planarSobolev m (F s) (slice_contDiff F hF s) (hp s)) =
          fun t => planarSobolev m (timeDerivative F t) (timeDerivative_contDiff F hF t)
            (timeDerivative_periodic F hF hp t) :=
        funext (fun t => (hasDerivAt_planarSobolev m F hF hp t).deriv)
      rw [he]
      exact ih (timeDerivative F) (timeDerivative_joint_contDiff F hF)
        (timeDerivative_periodic F hF hp)

/-- Every jointly smooth periodic physical family is actually C∞ in H^m. -/
theorem contDiff_planarSobolev (m : ℕ) (F : ℝ → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ t p k, F t (p + shift 1 k) = F t p) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun s => planarSobolev m (F s) (slice_contDiff F hF s) (hp s)) :=
  contDiff_infty.mpr (fun n => contDiff_order_planarSobolev m n F hF hp)

theorem hasDerivAt_projected_planarSobolev (m : ℕ) (F : ℝ → Plane → Plane)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hp : ∀ t p k, F t (p + shift 1 k) = F t p) (t : ℝ) :
    HasDerivAt (fun s => projection (m : ℝ)
      (planarSobolev m (F s) (slice_contDiff F hF s) (hp s)))
      (projection (m : ℝ) (planarSobolev m (timeDerivative F t)
        (timeDerivative_contDiff F hF t) (timeDerivative_periodic F hF hp t))) t :=
  ((projection (m : ℝ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_planarSobolev m F hF hp t)

end FlowAnalysis.SmoothSobolevFamily
