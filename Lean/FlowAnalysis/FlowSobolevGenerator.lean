module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FlowSobolevGroup
public import FlowAnalysis.RealSobolevScale
public import FlowAnalysis.SobolevBackgroundProduct
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

/-!
# The actual infinitesimal generator of the Sobolev flow pullback

Transport by a fixed smooth periodic field loses one derivative. It is
therefore extended from H^(m+1) to H^m, not as a bounded map on H^m. The
time derivative of flow pullback is first proved on genuine smooth fields
and then passed to every H^(m+1) input by locally uniform convergence of
the derivatives. The dense-domain approximation uses the actual H^m norms.
-/

noncomputable section

namespace FlowAnalysis.FlowSobolevGenerator

open Set Filter Periodization PhysicalStress CoreTransportSobolev
open RealSmoothSobolev RealSobolevScale PeriodicForwardFlow FlowSobolevGroup
open scoped Topology

abbrev Plane := ℝ × ℝ

def smoothGenerator (Z : Field) : SmoothField →ₗ[ℝ] SmoothField where
  toFun v := ⟨PhysicalStress.transport Z.value v, transport_contDiff Z.smooth (smooth v),
    transport_periodic Z.periodic (periodic v)⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact congrArg (fun L : Plane →L[ℝ] Plane => L (Z.value x))
      (fderiv_add ((smooth u).differentiable (by simp) x)
        ((smooth v).differentiable (by simp) x))
  map_smul' c v := by
    apply Subtype.ext
    funext x
    exact congrArg (fun L : Plane →L[ℝ] Plane => L (Z.value x))
      (fderiv_const_smul ((smooth v).differentiable (by simp) x) c)

theorem smoothGenerator_bounded (Z : Field) (m : ℕ) :
    boundedOnSmooth (m + 1) m (smoothGenerator Z) := by
  refine ⟨SobolevProductEstimates.transportConstant m *
    ‖planarSobolev (m + 2) Z.value Z.smooth Z.periodic‖,
    mul_nonneg (SobolevProductEstimates.transportConstant_nonneg m) (norm_nonneg _), ?_⟩
  intro v
  have h := SobolevProductEstimates.norm_quotientTransport_le m
    (SobolevLens.ofPeriodicPlanar Z.value Z.smooth Z.periodic)
    (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v))
  change ‖SmoothSobolev.ofSmoothVector m
    (SobolevLens.ofPeriodicPlanar (PhysicalStress.transport Z.value v)
      (transport_contDiff Z.smooth (smooth v)) (transport_periodic Z.periodic (periodic v)))‖ ≤ _
  rw [SobolevProductEstimates.ofPeriodicPlanar_transport]
  exact h

def generator (Z : Field) (m : ℕ) : Space (m + 1) →L[ℝ] Space m :=
  extendOperator (m + 1) m (smoothGenerator Z) (smoothGenerator_bounded Z m)

@[simp] theorem generator_ofSmooth (Z : Field) (m : ℕ) (v : SmoothField) :
    generator Z m (ofSmooth (m + 1) v) = ofSmooth m (smoothGenerator Z v) :=
  extendOperator_ofSmooth (m + 1) m _ _ v

/-- The ambient inclusion is an isometry, so derivatives can be checked
in the already defined Fourier Sobolev space. -/
theorem hasDerivAt_of_ambient (m : ℕ) (f : ℝ → Space m) (f' : Space m) (t : ℝ)
    (h : HasDerivAt (fun s => ambient m (f s)) (ambient m f') t) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_iff_tendsto] at h ⊢
  exact h

theorem pullback_ofSmooth_hasDerivAt (Z : Field)
    (hdiv : ∀ x, divergence Z.value x = 0) (m : ℕ) (v : SmoothField) (t : ℝ) :
    HasDerivAt (fun s => pullback Z hdiv m s (ofSmooth m v))
      (pullback Z hdiv m t (ofSmooth m (smoothGenerator Z v))) t := by
  let F : ℝ → Plane → Plane := fun s x => (v : Plane → Plane) (flow Z s x)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) :=
    (smooth v).comp (PeriodicFlowJoint.flow_contDiff Z)
  have hp : ∀ s x k, F s (x + shift 1 k) = F s x := fun s x k => by
    dsimp [F]
    rw [flow_shift, periodic]
  have hd (s : ℝ) : GlobalBackgroundEvolution.timeDerivative F s =
      fun x => (smoothGenerator Z v : Plane → Plane) (flow Z s x) := by
    funext x
    have htime : HasDerivAt (fun r : ℝ => (v : Plane → Plane) (flow Z r x))
        (fderiv ℝ (v : Plane → Plane) (flow Z s x) (Z.value (flow Z s x))) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => flow Z r x) s
        ((smooth v).differentiable (by simp) (flow Z s x)).hasFDerivAt
        (flow_hasDerivAt Z s x)
    exact (GlobalBackgroundEvolution.hasDerivAt_timeDerivative F hF s x).unique htime
  apply hasDerivAt_of_ambient
  have h := SmoothSobolevFamily.hasDerivAt_planarSobolev m F hF hp t
  have hc : (fun s => ambient m (pullback Z hdiv m s (ofSmooth m v))) =
      fun s => planarSobolev m (F s)
        (GlobalBackgroundEvolution.slice_contDiff F hF s) (hp s) := by
    funext s
    rw [pullback_ofSmooth, ambient_ofSmooth]
    rfl
  rw [hc, pullback_ofSmooth, ambient_ofSmooth]
  convert h using 1
  exact planarSobolev_congr m _ _ _ _ _ _ (hd t).symm

/-- Every member of the closed high-order space is the limit of actual
smooth physical fields in that very norm. -/
theorem exists_smooth_sequence (m : ℕ) (v : Space m) :
    ∃ w : ℕ → SmoothField, Tendsto (fun n => ofSmooth m (w n)) atTop (𝓝 v) := by
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp ((ofSmooth_dense m) v)
  choose z hz using hw
  exact ⟨z, by simpa only [hz] using hlim⟩

/-- The orbit derivative consumes exactly one derivative of the input.
Uniform convergence is only used on a fixed compact time neighborhood. -/
theorem pullback_hasDerivAt (Z : Field)
    (hdiv : ∀ x, divergence Z.value x = 0) (m : ℕ) (v : Space (m + 1)) (t : ℝ) :
    HasDerivAt (fun s => pullback Z hdiv m s (lower m (m + 1) (Nat.le_succ m) v))
      (pullback Z hdiv m t (generator Z m v)) t := by
  obtain ⟨w, hw⟩ := exists_smooth_sequence (m + 1) v
  obtain ⟨C, hC, hb⟩ := exists_compact_opNorm_bound Z hdiv m
    (Metric.closedBall t 1) (isCompact_closedBall t 1)
  have hgen : Tendsto (fun n => generator Z m (ofSmooth (m + 1) (w n))) atTop
      (𝓝 (generator Z m v)) := (generator Z m).continuous.tendsto v |>.comp hw
  have hu : TendstoUniformlyOn
      (fun n s => pullback Z hdiv m s (generator Z m (ofSmooth (m + 1) (w n))))
      (fun s => pullback Z hdiv m s (generator Z m v)) atTop (Metric.ball t 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hdist := (tendsto_iff_dist_tendsto_zero.mp hgen)
    have hsmall := (tendsto_order.mp hdist).2 (ε / (C + 1)) (by positivity)
    filter_upwards [hsmall] with n hn
    intro s hs
    have hb' := hb s (Metric.ball_subset_closedBall hs)
    calc
      dist (pullback Z hdiv m s (generator Z m v))
          (pullback Z hdiv m s (generator Z m (ofSmooth (m + 1) (w n))))
          ≤ C * dist (generator Z m v) (generator Z m (ofSmooth (m + 1) (w n))) :=
        ((pullback Z hdiv m s).dist_le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hb' dist_nonneg)
      _ < ε := by
        rw [dist_comm]
        have hh := (lt_div_iff₀ (show 0 < C + 1 by positivity)).mp hn
        nlinarith [dist_nonneg (x := generator Z m (ofSmooth (m + 1) (w n)))
          (y := generator Z m v)]
  apply hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hu
  · exact Eventually.of_forall fun n s _ => by
      simpa only [generator_ofSmooth] using pullback_ofSmooth_hasDerivAt Z hdiv m (w n) s
  · intro s _
    have h := ((pullback Z hdiv m s).continuous.comp
      (lower m (m + 1) (Nat.le_succ m)).continuous).tendsto v |>.comp hw
    simpa only [Function.comp_def, lower_ofSmooth] using h
  · exact Metric.mem_ball_self (by norm_num)

end FlowAnalysis.FlowSobolevGenerator
