module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothLinearEvolution
public import FlowAnalysis.FundamentalOperator

@[expose] public section

/-!
# Jointly smooth actual fundamental operator families

The coefficient alone is input.  The defined forward and inverse
Peano--Baker series are inverses for every continuous coefficient, even if
there is no global time bound.  The parameter regularity results are applied
to these actual series.  A jointly smooth coefficient therefore supplies
a jointly smooth fundamental family and its inverse.
-/

open Set
open scoped Topology

namespace FlowAnalysis.FundamentalParameter

noncomputable section

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

open FundamentalOperator

omit [CompleteSpace V] in
/-- A continuous coefficient has a bounded continuous replacement on any
interval needed to evaluate its fundamental series.  The equality of the
series is proved from equality of their actual iterated integrals. -/
theorem exists_bounded_replacement (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (t : ℝ) :
    ∃ B : ℝ → V →L[ℝ] V, Continuous B ∧ ∃ M : ℝ, 0 ≤ M ∧
      (∀ s, ‖B s‖ ≤ M) ∧ forward A t = forward B t ∧ inverse A t = inverse B t := by
  have hab : -|t| ≤ |t| := neg_le_self (abs_nonneg t)
  let B := fun s : ℝ => A (projIcc (-|t|) |t| hab s)
  have hB : Continuous B := hA.comp (continuous_subtype_val.comp continuous_projIcc)
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (-|t|) |t|)).exists_bound_of_continuousOn
    hA.continuousOn
  have hzero : (0 : ℝ) ∈ Icc (-|t|) |t| :=
    ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
  have ht : t ∈ Icc (-|t|) |t| := abs_le.mp (le_refl |t|)
  have hMn : 0 ≤ M := (norm_nonneg (A 0)).trans (hM 0 hzero)
  have hAB : EqOn A B (Icc (-|t|) |t|) := by
    intro s hs
    simp only [B, projIcc_of_mem hab hs]
  refine ⟨B, hB, M, hMn, fun s => hM _ (projIcc (-|t|) |t| hab s).property, ?_, ?_⟩
  · apply LinearEvolutionParameter.solution_eq_of_eqOn
      (leftCoefficient A) (leftCoefficient B) (-|t|) |t| hzero _ _ t ht
    intro s hs
    simp only [leftCoefficient, hAB hs]
  · apply LinearEvolutionParameter.solution_eq_of_eqOn
      (rightCoefficient A) (rightCoefficient B) (-|t|) |t| hzero _ _ t ht
    intro s hs
    simp only [rightCoefficient, hAB hs]

theorem inverse_comp_forward (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (t : ℝ) :
    (inverse A t).comp (forward A t) = ContinuousLinearMap.id ℝ V := by
  obtain ⟨B, hB, M, hMn, hb, hf, hi⟩ := exists_bounded_replacement A hA t
  rw [hf, hi]
  exact FundamentalOperator.inverse_comp_forward B hB M hMn hb t

theorem forward_comp_inverse (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (t : ℝ) :
    (forward A t).comp (inverse A t) = ContinuousLinearMap.id ℝ V := by
  obtain ⟨B, hB, M, hMn, hb, hf, hi⟩ := exists_bounded_replacement A hA t
  rw [hf, hi]
  exact FundamentalOperator.forward_comp_inverse B hB M hMn hb t

/-- No norm bound or invertibility assumption is required. -/
def fundamental (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (t : ℝ) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse' (forward A t) (inverse A t)
    (forward_comp_inverse A hA t) (inverse_comp_forward A hA t)

@[simp] theorem fundamental_coe (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (t : ℝ) :
    (fundamental A hA t : V →L[ℝ] V) = forward A t := rfl

@[simp] theorem fundamental_symm_coe (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (t : ℝ) :
    ((fundamental A hA t).symm : V →L[ℝ] V) = inverse A t := rfl

@[simp] theorem fundamental_initial (A : ℝ → V →L[ℝ] V) (hA : Continuous A) :
    fundamental A hA 0 = ContinuousLinearEquiv.refl ℝ V := by
  ext v
  change forward A 0 v = v
  simp

theorem fundamental_hasDerivAt (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (t : ℝ) :
    HasDerivAt (fun s => (fundamental A hA s : V →L[ℝ] V))
      ((-A t).comp (fundamental A hA t : V →L[ℝ] V)) t :=
  LinearEvolutionParameter.solution_hasDerivAt (leftCoefficient A)
    (leftCoefficient_continuous A hA) (ContinuousLinearMap.id ℝ V) t

theorem fundamental_symm_hasDerivAt (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (t : ℝ) :
    HasDerivAt (fun s => ((fundamental A hA s).symm : V →L[ℝ] V))
      (((fundamental A hA t).symm : V →L[ℝ] V).comp (A t)) t :=
  LinearEvolutionParameter.solution_hasDerivAt (rightCoefficient A)
    (rightCoefficient_continuous A hA) (ContinuousLinearMap.id ℝ V) t

section ContinuousParameters

variable {P : Type*} [TopologicalSpace P] [LocallyCompactSpace P]

theorem forward_joint_continuous (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A) :
    Continuous (fun p : ℝ × P => forward (fun s => A (s, p.2)) p.1) :=
  LinearEvolutionParameter.solution_joint_continuous
    (fun p => (ContinuousLinearMap.compL ℝ V V V) (-A p))
    ((ContinuousLinearMap.compL ℝ V V V).continuous.comp hA.neg)
    (fun _ => ContinuousLinearMap.id ℝ V) continuous_const

theorem inverse_joint_continuous (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A) :
    Continuous (fun p : ℝ × P => inverse (fun s => A (s, p.2)) p.1) :=
  LinearEvolutionParameter.solution_joint_continuous
    (fun p => (ContinuousLinearMap.compL ℝ V V V).flip (A p))
    ((ContinuousLinearMap.compL ℝ V V V).flip.continuous.comp hA)
    (fun _ => ContinuousLinearMap.id ℝ V) continuous_const

/-- A single actual family is defined for all spatial labels and times. -/
def family (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A) (x : P) (t : ℝ) : V ≃L[ℝ] V :=
  fundamental (fun s => A (s, x)) (hA.comp (continuous_id.prodMk continuous_const)) t

omit [LocallyCompactSpace P] in
@[simp] theorem family_coe (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A) (x : P) (t : ℝ) :
    (family A hA x t : V →L[ℝ] V) = forward (fun s => A (s, x)) t := rfl

omit [LocallyCompactSpace P] in
@[simp] theorem family_symm_coe (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A) (x : P) (t : ℝ) :
    ((family A hA x t).symm : V →L[ℝ] V) = inverse (fun s => A (s, x)) t := rfl

omit [LocallyCompactSpace P] in
@[simp] theorem family_initial (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A) (x : P) :
    family A hA x 0 = ContinuousLinearEquiv.refl ℝ V := fundamental_initial _ _

omit [LocallyCompactSpace P] in
theorem family_hasDerivAt (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A) (x : P) (t : ℝ) :
    HasDerivAt (fun s => (family A hA x s : V →L[ℝ] V))
      ((-A (t, x)).comp (family A hA x t : V →L[ℝ] V)) t :=
  fundamental_hasDerivAt _ _ t

omit [LocallyCompactSpace P] in
theorem family_symm_hasDerivAt (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A) (x : P) (t : ℝ) :
    HasDerivAt (fun s => ((family A hA x s).symm : V →L[ℝ] V))
      (((family A hA x t).symm : V →L[ℝ] V).comp (A (t, x))) t :=
  fundamental_symm_hasDerivAt _ _ t

theorem family_joint_continuous (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A) :
    Continuous (fun p : ℝ × P => (family A hA p.2 p.1 : V →L[ℝ] V)) :=
  forward_joint_continuous A hA

theorem family_symm_joint_continuous (A : ℝ × P → V →L[ℝ] V) (hA : Continuous A) :
    Continuous (fun p : ℝ × P => ((family A hA p.2 p.1).symm : V →L[ℝ] V)) :=
  inverse_joint_continuous A hA

end ContinuousParameters

section SmoothParameters

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem forward_joint_contDiff_of_order (n : ℕ) (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun p : ℝ × P => forward (fun s => A (s, p.2)) p.1) := by
  have hL : ContDiff ℝ n (fun B : V →L[ℝ] V => ContinuousLinearMap.compL ℝ V V V B) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V)
      (F := (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) (ContinuousLinearMap.compL ℝ V V V)
  exact SmoothLinearEvolution.solution_joint_contDiff_of_order n
    (fun p => ContinuousLinearMap.compL ℝ V V V (-A p)) (hL.comp hA.neg)
    (fun _ => ContinuousLinearMap.id ℝ V) contDiff_const

theorem inverse_joint_contDiff_of_order (n : ℕ) (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun p : ℝ × P => inverse (fun s => A (s, p.2)) p.1) := by
  have hR : ContDiff ℝ n (fun B : V →L[ℝ] V => (ContinuousLinearMap.compL ℝ V V V).flip B) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V)
      (F := (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) (ContinuousLinearMap.compL ℝ V V V).flip
  exact SmoothLinearEvolution.solution_joint_contDiff_of_order n
    (fun p => (ContinuousLinearMap.compL ℝ V V V).flip (A p)) (hR.comp hA)
    (fun _ => ContinuousLinearMap.id ℝ V) contDiff_const

theorem forward_joint_contDiff (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × P => forward (fun s => A (s, p.2)) p.1) :=
  contDiff_infty.mpr fun n => forward_joint_contDiff_of_order n A (contDiff_infty.mp hA n)

theorem inverse_joint_contDiff (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × P => inverse (fun s => A (s, p.2)) p.1) :=
  contDiff_infty.mpr fun n => inverse_joint_contDiff_of_order n A (contDiff_infty.mp hA n)

theorem family_joint_contDiff_of_order (n : ℕ) (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun p : ℝ × P => (family A hA.continuous p.2 p.1 : V →L[ℝ] V)) :=
  forward_joint_contDiff_of_order n A hA

theorem family_symm_joint_contDiff_of_order (n : ℕ) (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun p : ℝ × P => ((family A hA.continuous p.2 p.1).symm : V →L[ℝ] V)) :=
  inverse_joint_contDiff_of_order n A hA

theorem family_joint_contDiff (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × P => (family A hA.continuous p.2 p.1 : V →L[ℝ] V)) :=
  forward_joint_contDiff A hA

theorem family_symm_joint_contDiff (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × P => ((family A hA.continuous p.2 p.1).symm : V →L[ℝ] V)) :=
  inverse_joint_contDiff A hA

/-- The coefficient supplies an actual normalized, invertible, jointly
smooth fundamental family and its inverse, with both time equations. -/
theorem exists_joint_smooth_fundamental (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ∃ C : P → ℝ → V ≃L[ℝ] V,
      (∀ x, C x 0 = ContinuousLinearEquiv.refl ℝ V) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × P => (C p.2 p.1 : V →L[ℝ] V)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × P => ((C p.2 p.1).symm : V →L[ℝ] V)) ∧
      (∀ x t, HasDerivAt (fun s => (C x s : V →L[ℝ] V))
        ((-A (t, x)).comp (C x t : V →L[ℝ] V)) t) ∧
      (∀ x t, HasDerivAt (fun s => ((C x s).symm : V →L[ℝ] V))
        (((C x t).symm : V →L[ℝ] V).comp (A (t, x))) t) :=
  ⟨family A hA.continuous, family_initial A hA.continuous,
    family_joint_contDiff A hA, family_symm_joint_contDiff A hA,
    family_hasDerivAt A hA.continuous, family_symm_hasDerivAt A hA.continuous⟩

end SmoothParameters

end

end FlowAnalysis.FundamentalParameter
