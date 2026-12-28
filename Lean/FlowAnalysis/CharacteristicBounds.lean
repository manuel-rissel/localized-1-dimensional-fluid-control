module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.EulerianCharacteristic
public import FlowAnalysis.SmoothCompositionBounds

@[expose] public section

/-!
# Endpoint-linear finite-order bounds for the characteristic construction

The actual Eulerian fields are decomposed into two fixed smooth weighted
pullbacks of the endpoint fields.  Quantitative chain and product rules then
give, on any compact spacetime set, bounds for their derivatives of order `n`
using endpoint derivatives only through order `n`.  The bound is chosen before
the endpoint fields, so its independence of those fields is explicit.

This proves finite-order uniform derivative bounds.  The distinct Sobolev
estimate also needs volume change-of-variables estimates and
is not claimed here.
-/

open Set

namespace FlowAnalysis.CharacteristicBounds

open CharacteristicControl EulerianCharacteristic SmoothCompositionBounds

noncomputable section

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def initialFoot (flow : ℝ → E ≃ E) (p : ℝ × E) : E := (flow p.1).symm p.2

def finalFoot (flow : ℝ → E ≃ E) (T : ℝ) (p : ℝ × E) : E :=
  flow T (initialFoot flow p)

def pathWeight (flow : ℝ → E ≃ E) (κ : ℝ → E → ℝ) (T : ℝ) (p : ℝ × E) : ℝ :=
  cumulativeWeight (trajectoryCutoff flow κ (initialFoot flow p)) p.1 /
    cumulativeWeight (trajectoryCutoff flow κ (initialFoot flow p)) T

def controlWeight (flow : ℝ → E ≃ E) (κ : ℝ → E → ℝ) (T : ℝ) (p : ℝ × E) : ℝ :=
  κ p.1 p.2 / cumulativeWeight (trajectoryCutoff flow κ (initialFoot flow p)) T

def pathLeftCoefficient (flow : ℝ → E ≃ E) (C : E → ℝ → V ≃L[ℝ] V)
    (κ : ℝ → E → ℝ) (T : ℝ) (p : ℝ × E) : V →L[ℝ] V :=
  (1 - pathWeight flow κ T p) • (C (initialFoot flow p) p.1 : V →L[ℝ] V)

def pathRightCoefficient (flow : ℝ → E ≃ E) (C : E → ℝ → V ≃L[ℝ] V)
    (κ : ℝ → E → ℝ) (T : ℝ) (p : ℝ × E) : V →L[ℝ] V :=
  pathWeight flow κ T p • (C (initialFoot flow p) p.1 : V →L[ℝ] V).comp
    ((C (initialFoot flow p) T).symm : V →L[ℝ] V)

def controlLeftCoefficient (flow : ℝ → E ≃ E) (C : E → ℝ → V ≃L[ℝ] V)
    (κ : ℝ → E → ℝ) (T : ℝ) (p : ℝ × E) : V →L[ℝ] V :=
  (-controlWeight flow κ T p) • (C (initialFoot flow p) p.1 : V →L[ℝ] V)

def controlRightCoefficient (flow : ℝ → E ≃ E) (C : E → ℝ → V ≃L[ℝ] V)
    (κ : ℝ → E → ℝ) (T : ℝ) (p : ℝ × E) : V →L[ℝ] V :=
  controlWeight flow κ T p • (C (initialFoot flow p) p.1 : V →L[ℝ] V).comp
    ((C (initialFoot flow p) T).symm : V →L[ℝ] V)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace V] in
theorem eulerianRawPath_decomposition (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V) (p : ℝ × E) :
    eulerianRawPath flow C κ T v₀ v₁ p.1 p.2 =
      pathLeftCoefficient flow C κ T p (v₀ (initialFoot flow p)) +
      pathRightCoefficient flow C κ T p (v₁ (finalFoot flow T p)) := by
  simp only [eulerianRawPath, rawPath, endpointDisplacement, pathLeftCoefficient,
    pathRightCoefficient, pathWeight, initialFoot, finalFoot,
    smul_apply, ContinuousLinearMap.comp_apply, map_add,
    map_smul, map_sub, sub_smul, one_smul, smul_sub]
  simp only [sub_apply, smul_apply,
    ContinuousLinearEquiv.coe_coe]
  abel

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace V] in
theorem eulerianRawControl_decomposition (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V) (p : ℝ × E) :
    eulerianRawControl flow C κ T v₀ v₁ p.1 p.2 =
      controlLeftCoefficient flow C κ T p (v₀ (initialFoot flow p)) +
      controlRightCoefficient flow C κ T p (v₁ (finalFoot flow T p)) := by
  simp only [eulerianRawControl, rawControl, endpointDisplacement, controlLeftCoefficient,
    controlRightCoefficient, controlWeight, initialFoot, finalFoot, trajectoryCutoff,
    Equiv.apply_symm_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_sub, smul_sub, neg_smul]
  simp only [neg_apply, smul_apply,
    ContinuousLinearEquiv.coe_coe]
  abel

theorem coefficients_contDiff (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hinv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (flow p.1).symm p.2))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (C p.2 p.1 : V →L[ℝ] V)))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => κ p.1 p.2))
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (pathLeftCoefficient flow C κ T) ∧
      ContDiff ℝ (⊤ : ℕ∞) (pathRightCoefficient flow C κ T) ∧
      ContDiff ℝ (⊤ : ℕ∞) (controlLeftCoefficient flow C κ T) ∧
      ContDiff ℝ (⊤ : ℕ∞) (controlRightCoefficient flow C κ T) := by
  have hback := contDiff_fst.prodMk hinv
  have hlast := (contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
    (fun _ : ℝ × E => T)).prodMk hinv
  have hw := trajectoryWeight_contDiff flow κ hflow hκ
  have hden := hw.comp hlast
  have hα : ContDiff ℝ (⊤ : ℕ∞) (pathWeight flow κ T) :=
    (hw.comp hback).div hden (fun p => hc _)
  have hβ : ContDiff ℝ (⊤ : ℕ∞) (controlWeight flow κ T) :=
    hκ.div hden (fun p => hc _)
  have hCt := hC.comp hback
  have hCi := (fundamentalInverse_contDiff C hC).comp hlast
  exact ⟨(contDiff_const.sub hα).smul hCt, hα.smul (hCt.clm_comp hCi),
    hβ.neg.smul hCt, hβ.smul (hCt.clm_comp hCi)⟩

/-- The fixed characteristic construction has no loss of endpoint derivative
order in finite-order uniform bounds on a compact spacetime set.  The constant
is independent of both endpoint fields and both endpoint bounds. -/
theorem exists_eulerian_derivative_bound (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ)
    (hflow : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => flow p.1 p.2))
    (hinv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (flow p.1).symm p.2))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (C p.2 p.1 : V →L[ℝ] V)))
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => κ p.1 p.2))
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0)
    (K : Set (ℝ × E)) (hK : IsCompact K) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v₀ v₁ : E → V),
      ContDiff ℝ (⊤ : ℕ∞) v₀ → ContDiff ℝ (⊤ : ℕ∞) v₁ →
      ∀ M₀ M₁ : ℝ, 0 ≤ M₀ → 0 ≤ M₁ →
      (∀ j ≤ n, ∀ x ∈ initialFoot flow '' K, ‖iteratedFDeriv ℝ j v₀ x‖ ≤ M₀) →
      (∀ j ≤ n, ∀ x ∈ finalFoot flow T '' K, ‖iteratedFDeriv ℝ j v₁ x‖ ≤ M₁) →
      ∀ p ∈ K,
        ‖iteratedFDeriv ℝ n (fun q : ℝ × E => eulerianRawPath flow C κ T v₀ v₁ q.1 q.2) p‖ +
        ‖iteratedFDeriv ℝ n (fun q : ℝ × E => eulerianRawControl flow C κ T v₀ v₁ q.1 q.2) p‖ ≤
          B * (M₀ + M₁) := by
  obtain ⟨hA₀, hA₁, hB₀, hB₁⟩ := coefficients_contDiff flow C κ T hflow hinv hC hκ hc
  have hΦ₀ : ContDiff ℝ (⊤ : ℕ∞) (initialFoot flow) := hinv
  have hΦ₁ : ContDiff ℝ (⊤ : ℕ∞) (finalFoot flow T) :=
    hflow.comp ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
      (fun _ : ℝ × E => T)).prodMk hinv)
  obtain ⟨A₀, hA₀n, hA₀b⟩ := exists_weighted_pullback_bound
    (pathLeftCoefficient flow C κ T) (initialFoot flow) hA₀ hΦ₀ K hK n
  obtain ⟨A₁, hA₁n, hA₁b⟩ := exists_weighted_pullback_bound
    (pathRightCoefficient flow C κ T) (finalFoot flow T) hA₁ hΦ₁ K hK n
  obtain ⟨B₀, hB₀n, hB₀b⟩ := exists_weighted_pullback_bound
    (controlLeftCoefficient flow C κ T) (initialFoot flow) hB₀ hΦ₀ K hK n
  obtain ⟨B₁, hB₁n, hB₁b⟩ := exists_weighted_pullback_bound
    (controlRightCoefficient flow C κ T) (finalFoot flow T) hB₁ hΦ₁ K hK n
  refine ⟨A₀ + A₁ + B₀ + B₁, by positivity, ?_⟩
  intro v₀ v₁ hv₀ hv₁ M₀ M₁ hM₀ hM₁ hv₀b hv₁b p hp
  have hy := add_le_add
    (hA₀b v₀ hv₀ M₀ hM₀ hv₀b p hp) (hA₁b v₁ hv₁ M₁ hM₁ hv₁b p hp)
  have hh := add_le_add
    (hB₀b v₀ hv₀ M₀ hM₀ hv₀b p hp) (hB₁b v₁ hv₁ M₁ hM₁ hv₁b p hp)
  have hyEq : (fun q : ℝ × E => eulerianRawPath flow C κ T v₀ v₁ q.1 q.2) =
      fun q => pathLeftCoefficient flow C κ T q (v₀ (initialFoot flow q)) +
        pathRightCoefficient flow C κ T q (v₁ (finalFoot flow T q)) :=
    funext (eulerianRawPath_decomposition flow C κ T v₀ v₁)
  have hhEq : (fun q : ℝ × E => eulerianRawControl flow C κ T v₀ v₁ q.1 q.2) =
      fun q => controlLeftCoefficient flow C κ T q (v₀ (initialFoot flow q)) +
        controlRightCoefficient flow C κ T q (v₁ (finalFoot flow T q)) :=
    funext (eulerianRawControl_decomposition flow C κ T v₀ v₁)
  rw [hyEq, hhEq]
  have hdY := fun_iteratedFDeriv_add_apply (x := p)
    (contDiff_infty.mp (hA₀.clm_apply (hv₀.comp hΦ₀)) n).contDiffAt
    (contDiff_infty.mp (hA₁.clm_apply (hv₁.comp hΦ₁)) n).contDiffAt
  have hdH := fun_iteratedFDeriv_add_apply (x := p)
    (contDiff_infty.mp (hB₀.clm_apply (hv₀.comp hΦ₀)) n).contDiffAt
    (contDiff_infty.mp (hB₁.clm_apply (hv₁.comp hΦ₁)) n).contDiffAt
  dsimp only [Function.comp_def] at hdY hdH
  rw [hdY, hdH]
  have hn := add_le_add ((norm_add_le _ _).trans hy) ((norm_add_le _ _).trans hh)
  apply hn.trans
  nlinarith [mul_nonneg hA₀n hM₁, mul_nonneg hA₁n hM₀,
    mul_nonneg hB₀n hM₁, mul_nonneg hB₁n hM₀]

end

end FlowAnalysis.CharacteristicBounds
