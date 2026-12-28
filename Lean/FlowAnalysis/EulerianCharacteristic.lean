module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.CharacteristicControl
public import FlowAnalysis.SmoothParametricIntegral
public import FlowAnalysis.SpatialCommutator

@[expose] public section

/-!
# The smooth Eulerian characteristic construction

The fields here are exactly the interval-integral and inverse-flow formulas
from `CharacteristicControl`.  Their joint smoothness is proved from the
jointly smooth forward and inverse flow, cutoff, endpoint data, and fundamental
operator.  In particular, smoothness of the target field is not an assumption
of the Eulerian equation.  Smoothness of the inverse fundamental operator is
deduced from that of the operator itself.

The flow and fundamental operator are genuine equivalences satisfying actual
derivative equations.  Their existence and joint parameter smoothness remain
explicit input data; they are not replaced by an assumed transport equation.
-/

open MeasureTheory Set

namespace FlowAnalysis.EulerianCharacteristic

open CharacteristicControl SmoothParametricIntegral

noncomputable section

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]

omit [FiniteDimensional ℝ E] in
/-- Inversion is smooth on the actual continuous linear equivalences. -/
theorem fundamentalInverse_contDiff (C : E → ℝ → V ≃L[ℝ] V)
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (C p.2 p.1 : V →L[ℝ] V))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => ((C p.2 p.1).symm : V →L[ℝ] V)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
    (contDiffAt_map_inverse (n := (⊤ : ℕ∞)) (C p.2 p.1)).comp p hC.contDiffAt

omit [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
theorem trajectoryCutoff_contDiff (flow : ℝ → E ≃ E) (κ : ℝ → E → ℝ)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => κ p.1 p.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => trajectoryCutoff flow κ p.2 p.1) := by
  exact hκ.comp (contDiff_fst.prodMk hflow)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
theorem trajectoryWeight_contDiff (flow : ℝ → E ≃ E) (κ : ℝ → E → ℝ)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => κ p.1 p.2)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × E => cumulativeWeight (trajectoryCutoff flow κ p.2) p.1) := by
  exact contDiff_infty_primitive
    (fun p : ℝ × E => trajectoryCutoff flow κ p.2 p.1)
    (trajectoryCutoff_contDiff flow κ hflow hκ)

omit [FiniteDimensional ℝ E] in
/-- The characteristic endpoint displacement is smooth in the spatial label. -/
theorem displacement_contDiff (flow : ℝ → E ≃ E) (C : E → ℝ → V ≃L[ℝ] V)
    (T : ℝ) (v₀ v₁ : E → V)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (C p.2 p.1 : V →L[ℝ] V)))
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun ξ => endpointDisplacement (C ξ) T (v₀ ξ) (v₁ (flow T ξ))) := by
  have hCI := (fundamentalInverse_contDiff C hC).comp
    ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => T)).prodMk contDiff_id)
  have hX := hflow.comp
    ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => T)).prodMk contDiff_id)
  exact (hCI.clm_apply (h₁.comp hX)).sub h₀

/-- The actual integral formula is jointly smooth in time and characteristic
label.  Nonvanishing of the visiting denominator is the only division premise. -/
theorem characteristicRawPath_contDiff (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (C p.2 p.1 : V →L[ℝ] V)))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => κ p.1 p.2))
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E =>
      rawPath (C p.2) (trajectoryCutoff flow κ p.2) T
        (v₀ p.2) (v₁ (flow T p.2)) p.1) := by
  have hW := trajectoryWeight_contDiff flow κ hflow hκ
  have hden := hW.comp ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
    (fun _ : ℝ × E => T)).prodMk contDiff_snd)
  have hD := (displacement_contDiff flow C T v₀ v₁ hflow hC h₀ h₁).comp
    (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => p.2))
  exact hC.clm_apply ((h₀.comp contDiff_snd).add
    ((hW.div hden (fun p => hc p.2)).smul hD))

theorem characteristicRawControl_contDiff (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (C p.2 p.1 : V →L[ℝ] V)))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => κ p.1 p.2))
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E =>
      rawControl (C p.2) (trajectoryCutoff flow κ p.2) T
        (v₀ p.2) (v₁ (flow T p.2)) p.1) := by
  have hden := (trajectoryWeight_contDiff flow κ hflow hκ).comp
    ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × E => T)).prodMk contDiff_snd)
  have hD := (displacement_contDiff flow C T v₀ v₁ hflow hC h₀ h₁).comp
    (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => p.2))
  exact ((trajectoryCutoff_contDiff flow κ hflow hκ).div hden (fun p => hc p.2)).smul
    (hC.clm_apply hD)

/-- Smoothness of the constructed Eulerian state follows from the genuine
inverse-flow formula; it is not a target-field regularity assumption. -/
theorem eulerianRawPath_contDiff (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hinv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (flow p.1).symm p.2))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (C p.2 p.1 : V →L[ℝ] V)))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => κ p.1 p.2))
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E =>
      eulerianRawPath flow C κ T v₀ v₁ p.1 p.2) := by
  exact (characteristicRawPath_contDiff flow C κ T v₀ v₁ hflow hC hκ h₀ h₁ hc).comp
    (contDiff_fst.prodMk hinv)

theorem eulerianRawControl_contDiff (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hinv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (flow p.1).symm p.2))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (C p.2 p.1 : V →L[ℝ] V)))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => κ p.1 p.2))
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E =>
      eulerianRawControl flow C κ T v₀ v₁ p.1 p.2) := by
  exact (characteristicRawControl_contDiff flow C κ T v₀ v₁ hflow hC hκ h₀ h₁ hc).comp
    (contDiff_fst.prodMk hinv)

/-- The actual Eulerian transport equation, with all target-field derivatives
derived from the explicit smooth formula.  Only the flow and fundamental ODEs
are inputs.  It holds at every spatial point by surjectivity of the flow. -/
theorem eulerianRawPath_actual_equation (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V)
    (A : ℝ → E → V →L[ℝ] V) (U : ℝ → E → E)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hinv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (flow p.1).symm p.2))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (C p.2 p.1 : V →L[ℝ] V)))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => κ p.1 p.2))
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0)
    (t : ℝ) (x : E)
    (hX : ∀ ξ, HasDerivAt (fun s => flow s ξ) (U t (flow t ξ)) t)
    (hfund : ∀ ξ, HasDerivAt (fun s => (C ξ s : V →L[ℝ] V))
      (-(A t (flow t ξ)).comp (C ξ t : V →L[ℝ] V)) t) :
    deriv (fun s => eulerianRawPath flow C κ T v₀ v₁ s x) t +
      fderiv ℝ (eulerianRawPath flow C κ T v₀ v₁ t) x (U t x) +
      A t x (eulerianRawPath flow C κ T v₀ v₁ t x) =
      eulerianRawControl flow C κ T v₀ v₁ t x := by
  have hY := (eulerianRawPath_contDiff flow C κ T v₀ v₁
    hflow hinv hC hκ h₀ h₁ hc).differentiable (by simp)
  have hk : Continuous (trajectoryCutoff flow κ ((flow t).symm x)) :=
    (trajectoryCutoff_contDiff flow κ hflow hκ).continuous.comp
      (continuous_id.prodMk continuous_const)
  simpa only [Equiv.apply_symm_apply] using
    eulerianRawPath_transport_equation flow C κ T v₀ v₁ A U t ((flow t).symm x)
      _ (hY _).hasFDerivAt (hX _) hk (hfund _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace V] in
/-- Localization is joint in space and time, including the closed support. -/
theorem eulerianRawControl_joint_tsupport_subset (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V) :
    tsupport (fun p : ℝ × E => eulerianRawControl flow C κ T v₀ v₁ p.1 p.2) ⊆
      tsupport (fun p : ℝ × E => κ p.1 p.2) := by
  apply closure_mono
  intro p hp
  change eulerianRawControl flow C κ T v₀ v₁ p.1 p.2 ≠ 0 at hp
  change κ p.1 p.2 ≠ 0
  exact fun hz => hp (eulerianRawControl_eq_zero_of_cutoff_zero flow C κ T v₀ v₁ hz)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace V] in
theorem eulerianRawControl_hasCompactSupport (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V)
    (hκ : HasCompactSupport (fun p : ℝ × E => κ p.1 p.2)) :
    HasCompactSupport (fun p : ℝ × E => eulerianRawControl flow C κ T v₀ v₁ p.1 p.2) := by
  exact hκ.of_isClosed_subset isClosed_closure
    (eulerianRawControl_joint_tsupport_subset flow C κ T v₀ v₁)

/-- The same actual equation expressed with the two coordinate pieces of the
joint Fréchet derivative, for use by the physical gradient-commutator module. -/
theorem eulerianRawPath_actual_fderiv_equation (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V)
    (A : ℝ → E → V →L[ℝ] V) (U : ℝ → E → E)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hinv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (flow p.1).symm p.2))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (C p.2 p.1 : V →L[ℝ] V)))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => κ p.1 p.2))
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0)
    (t : ℝ) (x : E)
    (hX : ∀ ξ, HasDerivAt (fun s => flow s ξ) (U t (flow t ξ)) t)
    (hfund : ∀ ξ, HasDerivAt (fun s => (C ξ s : V →L[ℝ] V))
      (-(A t (flow t ξ)).comp (C ξ t : V →L[ℝ] V)) t) :
    let Y := fun p : ℝ × E => eulerianRawPath flow C κ T v₀ v₁ p.1 p.2
    fderiv ℝ Y (t, x) (1, 0) + fderiv ℝ Y (t, x) (0, U t x) +
      A t x (Y (t, x)) = eulerianRawControl flow C κ T v₀ v₁ t x := by
  dsimp only
  let ξ := (flow t).symm x
  have hY := (eulerianRawPath_contDiff flow C κ T v₀ v₁
    hflow hinv hC hκ h₀ h₁ hc).differentiable (by simp)
  have hk : Continuous (trajectoryCutoff flow κ ξ) :=
    (trajectoryCutoff_contDiff flow κ hflow hκ).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hchar := eulerianRawPath_along_flow_hasDerivAt flow C κ T v₀ v₁ A t ξ
    hk (hfund ξ)
  have he := transport_equation_of_characteristic
    (fun p : ℝ × E => eulerianRawPath flow C κ T v₀ v₁ p.1 p.2)
    (fun s => flow s ξ) t (U t (flow t ξ)) (A t (flow t ξ))
    (eulerianRawControl flow C κ T v₀ v₁ t (flow t ξ))
    _ (hY _).hasFDerivAt (hX ξ) hchar
  simpa only [ξ, Equiv.apply_symm_apply] using he

end

section Physical

open SpatialCommutator

/-- The multiplication coefficient is the actual spatial derivative of the
background field, not an independent matrix-valued surrogate. -/
noncomputable def spatialCoefficient (U : SpaceTime → Vec) (t : ℝ) (x : Vec) :
    Vec →L[ℝ] Vec :=
  (fderiv ℝ U (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec)

/-- The constructed fields solve the genuine physical linearized transport
operator used in `SpatialCommutator`. -/
theorem eulerianRawPath_linearizedOperator (flow : ℝ → Vec ≃ Vec)
    (C : Vec → ℝ → Vec ≃L[ℝ] Vec) (κ : ℝ → Vec → ℝ) (T : ℝ) (v₀ v₁ : Vec → Vec)
    (U : SpaceTime → Vec)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : SpaceTime => flow p.1 p.2))
    (hinv : ContDiff ℝ (⊤ : ℕ∞) (fun p : SpaceTime => (flow p.1).symm p.2))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : SpaceTime => (C p.2 p.1 : Vec →L[ℝ] Vec)))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : SpaceTime => κ p.1 p.2))
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0)
    (t : ℝ) (x : Vec)
    (hX : ∀ ξ, HasDerivAt (fun s => flow s ξ) (U (t, flow t ξ)) t)
    (hfund : ∀ ξ, HasDerivAt (fun s => (C ξ s : Vec →L[ℝ] Vec))
      (-(spatialCoefficient U t (flow t ξ)).comp (C ξ t : Vec →L[ℝ] Vec)) t) :
    linearizedOperator U (fun p => eulerianRawPath flow C κ T v₀ v₁ p.1 p.2) (t, x) =
      eulerianRawControl flow C κ T v₀ v₁ t x := by
  simpa only [linearizedOperator, timeDirection, spatialCoefficient,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
    eulerianRawPath_actual_fderiv_equation flow C κ T v₀ v₁
      (spatialCoefficient U) (fun s p => U (s, p))
      hflow hinv hC hκ h₀ h₁ hc t x hX hfund

end Physical

end FlowAnalysis.EulerianCharacteristic
