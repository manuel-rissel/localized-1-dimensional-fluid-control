module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearEvolution
public import FlowAnalysis.CharacteristicControl

@[expose] public section

/-!
# Constructing the fundamental operator and its inverse

The coefficient is actual input data. Two convergent iterated-integral series
construct C and D satisfying C' = -A C and D' = D A. Product differentiation
and linear-ODE uniqueness prove both inverse identities. Thus invertibility
is a theorem, not an assumed property of a hypothetical solution.
-/

open Set
open scoped Topology

namespace FlowAnalysis.FundamentalOperator

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Left multiplication by the negative coefficient, acting on operators. -/
def leftCoefficient (A : ℝ → V →L[ℝ] V) (t : ℝ) :
    (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  ContinuousLinearMap.compL ℝ V V V (-A t)

/-- Right multiplication by the coefficient constructs the inverse equation. -/
def rightCoefficient (A : ℝ → V →L[ℝ] V) (t : ℝ) :
    (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  (ContinuousLinearMap.compL ℝ V V V).flip (A t)

omit [CompleteSpace V] in
theorem leftCoefficient_norm_le (A : ℝ → V →L[ℝ] V) (t : ℝ) :
    ‖leftCoefficient A t‖ ≤ ‖A t‖ := by
  apply (leftCoefficient A t).opNorm_le_bound (norm_nonneg _)
  intro B
  change ‖(-A t).comp B‖ ≤ ‖A t‖ * ‖B‖
  simpa only [norm_neg] using ContinuousLinearMap.opNorm_comp_le (-A t) B

omit [CompleteSpace V] in
theorem rightCoefficient_norm_le (A : ℝ → V →L[ℝ] V) (t : ℝ) :
    ‖rightCoefficient A t‖ ≤ ‖A t‖ := by
  apply (rightCoefficient A t).opNorm_le_bound (norm_nonneg _)
  intro B
  change ‖B.comp (A t)‖ ≤ ‖A t‖ * ‖B‖
  simpa only [mul_comm] using ContinuousLinearMap.opNorm_comp_le B (A t)

omit [CompleteSpace V] in
theorem leftCoefficient_continuous (A : ℝ → V →L[ℝ] V) (hA : Continuous A) :
    Continuous (leftCoefficient A) :=
  (ContinuousLinearMap.compL ℝ V V V).continuous.comp hA.neg

omit [CompleteSpace V] in
theorem rightCoefficient_continuous (A : ℝ → V →L[ℝ] V) (hA : Continuous A) :
    Continuous (rightCoefficient A) :=
  (ContinuousLinearMap.compL ℝ V V V).flip.continuous.comp hA

/-- The forward fundamental operator, defined by an actual convergent series. -/
def forward (A : ℝ → V →L[ℝ] V) : ℝ → V →L[ℝ] V :=
  LinearEvolution.solution (leftCoefficient A) (ContinuousLinearMap.id ℝ V)

/-- The independently constructed candidate inverse. -/
def inverse (A : ℝ → V →L[ℝ] V) : ℝ → V →L[ℝ] V :=
  LinearEvolution.solution (rightCoefficient A) (ContinuousLinearMap.id ℝ V)

omit [CompleteSpace V] in
@[simp] theorem forward_initial (A : ℝ → V →L[ℝ] V) :
    forward A 0 = ContinuousLinearMap.id ℝ V := by simp [forward]

omit [CompleteSpace V] in
@[simp] theorem inverse_initial (A : ℝ → V →L[ℝ] V) :
    inverse A 0 = ContinuousLinearMap.id ℝ V := by simp [inverse]

theorem forward_hasDerivAt (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    HasDerivAt (forward A) ((-A t).comp (forward A t)) t :=
  LinearEvolution.solution_hasDerivAt (leftCoefficient A) (leftCoefficient_continuous A hA)
    M hM (fun s => (leftCoefficient_norm_le A s).trans (hbound s)) _ t

theorem inverse_hasDerivAt (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    HasDerivAt (inverse A) ((inverse A t).comp (A t)) t :=
  LinearEvolution.solution_hasDerivAt (rightCoefficient A) (rightCoefficient_continuous A hA)
    M hM (fun s => (rightCoefficient_norm_le A s).trans (hbound s)) _ t

/-- D C has actual derivative zero, and equals identity at the initial time. -/
theorem inverse_comp_forward (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    (inverse A t).comp (forward A t) = ContinuousLinearMap.id ℝ V := by
  have hd : ∀ s, HasDerivAt (fun r => (inverse A r).comp (forward A r)) 0 s := by
    intro s
    simpa only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.neg_comp, add_neg_cancel] using
      (inverse_hasDerivAt A hA M hM hbound s).clm_comp
        (forward_hasDerivAt A hA M hM hbound s)
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [inverse_initial, forward_initial, ContinuousLinearMap.id_comp] using hh

/-- The other inverse identity follows from the actual commutator ODE and
its uniqueness. No finite-dimensionality assumption is needed. -/
theorem forward_comp_inverse (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    (forward A t).comp (inverse A t) = ContinuousLinearMap.id ℝ V := by
  let B := fun s => leftCoefficient A s + rightCoefficient A s
  have hB : ∀ s, ‖B s‖ ≤ 2 * M := by
    intro s
    calc
      ‖B s‖ ≤ ‖leftCoefficient A s‖ + ‖rightCoefficient A s‖ := by
        exact norm_add_le (leftCoefficient A s) (rightCoefficient A s)
      _ ≤ M + M := add_le_add ((leftCoefficient_norm_le A s).trans (hbound s))
        ((rightCoefficient_norm_le A s).trans (hbound s))
      _ = 2 * M := by ring
  have hf : ∀ s, HasDerivAt (fun r => (forward A r).comp (inverse A r))
      (B s ((forward A s).comp (inverse A s))) s := by
    intro s
    simpa only [B, add_apply, leftCoefficient, rightCoefficient,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_assoc] using
      (forward_hasDerivAt A hA M hM hbound s).clm_comp
        (inverse_hasDerivAt A hA M hM hbound s)
  have hg : ∀ s, HasDerivAt (fun _ : ℝ => ContinuousLinearMap.id ℝ V)
      (B s (ContinuousLinearMap.id ℝ V)) s := by
    intro s
    simpa [B, leftCoefficient, rightCoefficient] using
      hasDerivAt_const s (ContinuousLinearMap.id ℝ V)
  have heq := LinearEvolution.solution_unique B (2 * M) (by positivity) hB _ _ hf hg
    (by simp)
  exact congrFun heq t

/-- An actual continuous linear equivalence at every time, constructed solely
from the bounded continuous coefficient and its iterated integrals. -/
def fundamental (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse' (forward A t) (inverse A t)
    (forward_comp_inverse A hA M hM hbound t) (inverse_comp_forward A hA M hM hbound t)

@[simp] theorem fundamental_coe (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    (fundamental A hA M hM hbound t : V →L[ℝ] V) = forward A t := rfl

@[simp] theorem fundamental_symm_coe (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    ((fundamental A hA M hM hbound t).symm : V →L[ℝ] V) = inverse A t := rfl

@[simp] theorem fundamental_initial (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) :
    fundamental A hA M hM hbound 0 = ContinuousLinearEquiv.refl ℝ V := by
  ext x
  change forward A 0 x = x
  simp

theorem fundamental_hasDerivAt (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    HasDerivAt (fun s => (fundamental A hA M hM hbound s : V →L[ℝ] V))
      ((-A t).comp (fundamental A hA M hM hbound t : V →L[ℝ] V)) t :=
  forward_hasDerivAt A hA M hM hbound t


/-- The inverse equation is also an actual derivative of the constructed map. -/
theorem fundamental_symm_hasDerivAt (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    HasDerivAt (fun s => ((fundamental A hA M hM hbound s).symm : V →L[ℝ] V))
      (((fundamental A hA M hM hbound t).symm : V →L[ℝ] V).comp (A t)) t :=
  inverse_hasDerivAt A hA M hM hbound t

theorem fundamental_norm_le (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    ‖(fundamental A hA M hM hbound t : V →L[ℝ] V)‖ ≤ Real.exp (M * |t|) := by
  have hh := LinearEvolution.solution_norm_le (leftCoefficient A) M hM
    (fun s => (leftCoefficient_norm_le A s).trans (hbound s)) (ContinuousLinearMap.id ℝ V) t
  apply hh.trans
  exact mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le

theorem fundamental_symm_norm_le (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t : ℝ) :
    ‖((fundamental A hA M hM hbound t).symm : V →L[ℝ] V)‖ ≤ Real.exp (M * |t|) := by
  have hh := LinearEvolution.solution_norm_le (rightCoefficient A) M hM
    (fun s => (rightCoefficient_norm_le A s).trans (hbound s)) (ContinuousLinearMap.id ℝ V) t
  apply hh.trans
  exact mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le

/-- Time smoothness is a conclusion from coefficient smoothness. No spatial
label smoothness is asserted here. -/
theorem fundamental_contDiff (A : ℝ → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t => (fundamental A hA.continuous M hM hbound t : V →L[ℝ] V)) := by
  have hL : ContDiff ℝ (⊤ : ℕ∞)
      (fun B : V →L[ℝ] V => ContinuousLinearMap.compL ℝ V V V B) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V)
      (F := (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) (ContinuousLinearMap.compL ℝ V V V)
  exact LinearEvolution.solution_contDiff (leftCoefficient A)
    (hL.comp hA.neg) M hM
    (fun s => (leftCoefficient_norm_le A s).trans (hbound s)) _

theorem fundamental_symm_contDiff (A : ℝ → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t => ((fundamental A hA.continuous M hM hbound t).symm : V →L[ℝ] V)) := by
  exact LinearEvolution.solution_contDiff (rightCoefficient A)
    ((ContinuousLinearMap.compL ℝ V V V).flip.contDiff.comp hA) M hM
    (fun s => (rightCoefficient_norm_le A s).trans (hbound s)) _

/-- Translation of the actual construction to an arbitrary initial time. -/
def fundamentalFrom (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t₀ t : ℝ) : V ≃L[ℝ] V :=
  fundamental (fun s => A (t₀ + s)) (hA.comp (continuous_const.add continuous_id))
    M hM (fun s => hbound (t₀ + s)) (t - t₀)

@[simp] theorem fundamentalFrom_initial (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t₀ : ℝ) :
    fundamentalFrom A hA M hM hbound t₀ t₀ = ContinuousLinearEquiv.refl ℝ V := by
  simp [fundamentalFrom]

theorem fundamentalFrom_hasDerivAt (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t₀ t : ℝ) :
    HasDerivAt (fun s => (fundamentalFrom A hA M hM hbound t₀ s : V →L[ℝ] V))
      ((-A t).comp (fundamentalFrom A hA M hM hbound t₀ t : V →L[ℝ] V)) t := by
  have hh := (fundamental_hasDerivAt (fun s => A (t₀ + s))
    (hA.comp (continuous_const.add continuous_id)) M hM (fun s => hbound (t₀ + s)) (t - t₀)).scomp t ((hasDerivAt_id t).sub_const t₀)
  simpa only [fundamentalFrom, Function.comp_def, id_eq, add_sub_cancel, one_smul] using hh

theorem fundamentalFrom_symm_hasDerivAt (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (t₀ t : ℝ) :
    HasDerivAt (fun s => ((fundamentalFrom A hA M hM hbound t₀ s).symm : V →L[ℝ] V))
      (((fundamentalFrom A hA M hM hbound t₀ t).symm : V →L[ℝ] V).comp (A t)) t := by
  have hh := (fundamental_symm_hasDerivAt (fun s => A (t₀ + s))
    (hA.comp (continuous_const.add continuous_id)) M hM (fun s => hbound (t₀ + s)) (t - t₀)).scomp t ((hasDerivAt_id t).sub_const t₀)
  simpa only [fundamentalFrom, Function.comp_def, id_eq, add_sub_cancel, one_smul] using hh

/-- Existence on any compact interval needs only continuity there. The
coefficient is actually extended by the continuous interval projection; its
norm bound is proved by compactness. No global bound is supplied as an input. -/
theorem exists_fundamental_on_interval (A : ℝ → V →L[ℝ] V) (a b t₀ : ℝ)
    (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    ∃ C : ℝ → V ≃L[ℝ] V, C t₀ = ContinuousLinearEquiv.refl ℝ V ∧
      (∀ t ∈ Icc a b, HasDerivAt (fun s => (C s : V →L[ℝ] V))
        ((-A t).comp (C t : V →L[ℝ] V)) t) ∧
      (∀ t ∈ Icc a b, HasDerivAt (fun s => ((C s).symm : V →L[ℝ] V))
        (((C t).symm : V →L[ℝ] V).comp (A t)) t) := by
  let Aext := fun t : ℝ => A (projIcc a b hab t)
  have hcont : Continuous Aext :=
    (continuousOn_iff_continuous_domRestrict.mp hA).comp continuous_projIcc
  obtain ⟨M, hbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hM : 0 ≤ M := (norm_nonneg (A a)).trans (hbound a ⟨le_rfl, hab⟩)
  have hext : ∀ t, ‖Aext t‖ ≤ M := fun t => hbound _ (projIcc a b hab t).property
  refine ⟨fundamentalFrom Aext hcont M hM hext t₀,
    fundamentalFrom_initial Aext hcont M hM hext t₀, ?_, ?_⟩
  · intro t ht
    simpa [Aext, projIcc_of_mem hab ht] using
      fundamentalFrom_hasDerivAt Aext hcont M hM hext t₀ t
  · intro t ht
    simpa [Aext, projIcc_of_mem hab ht] using
      fundamentalFrom_symm_hasDerivAt Aext hcont M hM hext t₀ t

/-- Direct discharge of the homogeneous-operator input to the characteristic
control formula. The remaining cutoff and endpoint data are its actual inputs. -/
theorem constructed_rawPath_controlled_equation (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M)
    (κ : ℝ → ℝ) (hκ : Continuous κ) (T : ℝ) (v₀ v₁ : V) (t : ℝ) :
    deriv (CharacteristicControl.rawPath (fundamental A hA M hM hbound) κ T v₀ v₁) t +
      A t (CharacteristicControl.rawPath (fundamental A hA M hM hbound) κ T v₀ v₁ t) =
      CharacteristicControl.rawControl (fundamental A hA M hM hbound) κ T v₀ v₁ t :=
  CharacteristicControl.rawPath_controlled_equation (fundamental A hA M hM hbound)
    κ T v₀ v₁ A t hκ (fundamental_hasDerivAt A hA M hM hbound t)

theorem constructed_rawPath_initial (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M)
    (κ : ℝ → ℝ) (T : ℝ) (v₀ v₁ : V) :
    CharacteristicControl.rawPath (fundamental A hA M hM hbound) κ T v₀ v₁ 0 = v₀ :=
  CharacteristicControl.rawPath_initial _ κ T v₀ v₁ (fundamental_initial A hA M hM hbound)

theorem constructed_rawPath_final (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M)
    (κ : ℝ → ℝ) (T : ℝ) (v₀ v₁ : V)
    (hden : CharacteristicControl.cumulativeWeight κ T ≠ 0) :
    CharacteristicControl.rawPath (fundamental A hA M hM hbound) κ T v₀ v₁ T = v₁ :=
  CharacteristicControl.rawPath_final _ κ T v₀ v₁ hden


/-- On a prescribed compact interval the characteristic formula has an
actually constructed invertible homogeneous operator. Its existence,
normalization and ODE are discharged using only continuity of A there. -/
theorem exists_constructed_characteristic_control_on_interval
    (A : ℝ → V →L[ℝ] V) (T : ℝ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (κ : ℝ → ℝ) (hκ : Continuous κ)
    (v₀ v₁ : V) (hden : CharacteristicControl.cumulativeWeight κ T ≠ 0) :
    ∃ C : ℝ → V ≃L[ℝ] V,
      C 0 = ContinuousLinearEquiv.refl ℝ V ∧
      (∀ t ∈ Icc 0 T, HasDerivAt (fun s => (C s : V →L[ℝ] V))
        ((-A t).comp (C t : V →L[ℝ] V)) t) ∧
      CharacteristicControl.rawPath C κ T v₀ v₁ 0 = v₀ ∧
      CharacteristicControl.rawPath C κ T v₀ v₁ T = v₁ ∧
      (∀ t ∈ Icc 0 T,
        deriv (CharacteristicControl.rawPath C κ T v₀ v₁) t +
          A t (CharacteristicControl.rawPath C κ T v₀ v₁ t) =
          CharacteristicControl.rawControl C κ T v₀ v₁ t) := by
  obtain ⟨C, hC0, hC, _⟩ := exists_fundamental_on_interval A 0 T 0 hT hA
  refine ⟨C, hC0, hC, CharacteristicControl.rawPath_initial C κ T v₀ v₁ hC0,
    CharacteristicControl.rawPath_final C κ T v₀ v₁ hden, ?_⟩
  exact fun t ht => CharacteristicControl.rawPath_controlled_equation C κ T v₀ v₁ A t hκ (hC t ht)

end
end FlowAnalysis.FundamentalOperator
