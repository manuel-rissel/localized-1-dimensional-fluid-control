module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Smooth dependence of a compact interval integral on its parameters

The integral in the visiting-weight construction is an actual Bochner interval
integral.  This module derives its joint smoothness from that of the integrand.
The proof uses differentiation under the integral sign, with a locally uniform
bound obtained from compactness of a parameter ball times the integration
interval.  No smoothness or derivative formula for the integral is assumed.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace FlowAnalysis.SmoothParametricIntegral

noncomputable section

universe u

variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]

omit [CompleteSpace V] in
/-- A continuous, jointly continuous family of actual parameter derivatives
can be integrated over any fixed compact time interval. -/
theorem hasFDerivAt_intervalIntegral
    (F : E × ℝ → V) (D : E × ℝ → E →L[ℝ] V)
    (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x t, HasFDerivAt (fun z => F (z, t)) (D (x, t)) x)
    (a b : ℝ) (x : E) :
    HasFDerivAt (fun z => ∫ t in a..b, F (z, t))
      (∫ t in a..b, D (x, t)) x := by
  let : SecondCountableTopologyEither ℝ V := secondCountableTopologyEither_of_left _ _
  let : SecondCountableTopologyEither ℝ (E →L[ℝ] V) :=
    secondCountableTopologyEither_of_left _ _
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_uIcc : IsCompact (uIcc a b))).exists_bound_of_continuousOn hD.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z t => F (z, t)) (F' := fun z t => D (z, t))
    (s := Metric.ball x 1) (bound := fun _ => M) (Metric.ball_mem_nhds x (by norm_num))
  · exact Filter.Eventually.of_forall fun z =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t ht z hz =>
      hM (z, t) ⟨Metric.ball_subset_closedBall hz, uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t _ z _ => hd z t

/-- The derivative in the parameter variable, formed from the actual joint
Fréchet derivative. -/
def parameterDerivative (F : E × ℝ → V) (p : E × ℝ) : E →L[ℝ] V :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [FiniteDimensional ℝ E] [CompleteSpace V] in
theorem parameterDerivative_hasFDerivAt (F : E × ℝ → V)
    (hF : Differentiable ℝ F) (x : E) (t : ℝ) :
    HasFDerivAt (fun z => F (z, t)) (parameterDerivative F (x, t)) x := by
  exact (hF (x, t)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))

omit [FiniteDimensional ℝ E] [CompleteSpace V] in
theorem parameterDerivative_contDiff (n : ℕ) (F : E × ℝ → V)
    (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (parameterDerivative F) := by
  exact (hF.fderiv_right (le_refl _)).clm_comp contDiff_const

/-- Fixed-endpoint interval integration preserves every finite differentiability
order.  The induction differentiates the actual integral, not a formal series. -/
theorem contDiff_intervalIntegral (n : ℕ) (F : E × ℝ → V)
    (hF : ContDiff ℝ n F) (a b : ℝ) :
    ContDiff ℝ n (fun x => ∫ t in a..b, F (x, t)) := by
  induction n generalizing V with
  | zero =>
      exact contDiff_zero.mpr
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x t => F (x, t)) hF.continuous a b)
  | succ n ih =>
      rw [show (↑(n + 1) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp]
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨fun x => ∫ t in a..b, parameterDerivative F (x, t),
        ih (parameterDerivative F) (parameterDerivative_contDiff n F hF), ?_⟩
      intro x
      exact hasFDerivAt_intervalIntegral F (parameterDerivative F)
        hF.continuous (parameterDerivative_contDiff n F hF).continuous
        (parameterDerivative_hasFDerivAt F (hF.differentiable (by simp))) a b x

/-- The fixed-endpoint integral of a jointly smooth integrand is jointly smooth
in all finite-dimensional parameters. -/
theorem contDiff_infty_intervalIntegral (F : E × ℝ → V)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ t in a..b, F (x, t)) := by
  exact contDiff_infty.mpr fun n => contDiff_intervalIntegral n F
    ((contDiff_infty.mp hF) n) a b

/-- A variable-endpoint primitive is smooth jointly in its endpoint and its
other parameters.  Rescaling the interval proves this also at endpoint zero
and for negative endpoints. -/
theorem contDiff_infty_primitive (F : ℝ × E → V)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => ∫ t in (0 : ℝ)..p.1, F (t, p.2)) := by
  let G : (ℝ × E) × ℝ → V := fun q => F (q.1.1 * q.2, q.1.2)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := hF.comp
    ((contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd)
  have hI := contDiff_infty_intervalIntegral G hG 0 1
  have h := contDiff_fst.smul hI
  convert h using 1
  funext p
  simpa [G] using
    (intervalIntegral.smul_integral_comp_mul_left (fun t => F (t, p.2))
      (a := 0) (b := 1) p.1).symm

end

end FlowAnalysis.SmoothParametricIntegral
