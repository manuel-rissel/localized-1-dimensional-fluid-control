module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DerivativeEnergyCancellation
public import FlowAnalysis.DifferentiatedPullback

@[expose] public section

/-!
# Coordinate detection and norm control for physical derivative tensors

All values of a multilinear map on coordinate directions determine the map.
The finite-dimensional inverse estimate yields a constant controlling its
operator norm by those coordinate values.  This is the missing direction
when converting square-integrable Frechet jets to coordinate derivatives.
-/

noncomputable section

namespace FlowAnalysis.PlaneTensorCoordinates

open Concentration

abbrev Plane := ℝ × ℝ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def coordinateEvaluation (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) V →ₗ[ℝ]
      ((Fin n → Fin 2) → V) where
  toFun T a := T (fun i => Module.Basis.finTwoProd ℝ (a i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinateEvaluation_injective (n : ℕ) :
    Function.Injective (coordinateEvaluation (V := V) n) := by
  intro T S h
  have heq : T.toMultilinearMap = S.toMultilinearMap :=
    Module.Basis.ext_multilinear (fun _ => Module.Basis.finTwoProd ℝ)
      (fun a => congrFun h a)
  ext v
  exact congrArg (fun L : MultilinearMap ℝ (fun _ : Fin n => Plane) V => L v) heq

/-- The constant depends only on the derivative order and the finite
dimensional target, and not on the tensor being evaluated. -/
theorem exists_norm_le_coordinate_sum [FiniteDimensional ℝ V] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) V,
        ‖T‖ ≤ C * ∑ a : Fin n → Fin 2, ‖T (fun i => Module.Basis.finTwoProd ℝ (a i))‖ := by
  classical
  let : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) V) :=
    FiniteDimensional.of_injective (coordinateEvaluation n) (coordinateEvaluation_injective n)
  obtain ⟨C, _, hC⟩ := (coordinateEvaluation (V := V) n).injective_iff_antilipschitz.mp
    (coordinateEvaluation_injective n)
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro T
  have ht : ‖T‖ ≤ C * ‖coordinateEvaluation n T‖ := by
    simpa only [dist_zero_right, map_zero] using hC.le_mul_dist T 0
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
  intro a
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

theorem exists_norm_sq_le_coordinate_sq_sum [FiniteDimensional ℝ V] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) V,
        ‖T‖ ^ 2 ≤ C *
          ∑ a : Fin n → Fin 2, ‖T (fun i => Module.Basis.finTwoProd ℝ (a i))‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := exists_norm_le_coordinate_sum (V := V) n
  refine ⟨B ^ 2 * (Fintype.card (Fin n → Fin 2) : ℝ), by positivity, ?_⟩
  intro T
  calc
    _ ≤ (B * ∑ a : Fin n → Fin 2, ‖T (fun i => Module.Basis.finTwoProd ℝ (a i))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hb T) 2
    _ = B ^ 2 * (∑ a : Fin n → Fin 2,
        ‖T (fun i => Module.Basis.finTwoProd ℝ (a i))‖) ^ 2 := mul_pow _ _ _
    _ ≤ B ^ 2 * ((Fintype.card (Fin n → Fin 2) : ℝ) *
        ∑ a : Fin n → Fin 2, ‖T (fun i => Module.Basis.finTwoProd ℝ (a i))‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [Finset.card_univ] using (sq_sum_le_card_mul_sum_sq
        (s := Finset.univ) (f := fun a : Fin n → Fin 2 =>
          ‖T (fun i => Module.Basis.finTwoProd ℝ (a i))‖))
    _ = _ := by ring

/-- Directions are listed in the order in which actual derivatives are
taken.  The last argument of the multilinear tensor is differentiated first. -/
def reversedCoordinates : {n : ℕ} → (Fin n → Fin 2) → List (Fin 2)
  | 0, _ => []
  | n + 1, a => a (Fin.last n) :: reversedCoordinates (fun i => a (Fin.castSucc i))

theorem reversedCoordinates_length {n : ℕ} (a : Fin n → Fin 2) :
    (reversedCoordinates a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [reversedCoordinates, List.length_cons, ih]

theorem basis_eq_coordinateDirection (i : Fin 2) :
    Module.Basis.finTwoProd ℝ i = DistributionAffine2D.coordinateDirection i := by
  fin_cases i <;> simp

/-- Evaluation of the actual Frechet tensor agrees with the actual iterated
coordinate derivatives, with their order accounted for explicitly. -/
theorem iteratedFDeriv_coordinate_eq_word (n : ℕ) (v : Plane → V)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (a : Fin n → Fin 2) (x : Plane) :
    iteratedFDeriv ℝ n v x (fun i => Module.Basis.finTwoProd ℝ (a i)) =
      directionalWord ((reversedCoordinates a).map DistributionAffine2D.coordinateDirection) v x := by
  induction n generalizing v with
  | zero => simp only [iteratedFDeriv_zero_apply, reversedCoordinates, List.map_nil, directionalWord]
  | succ n ih =>
    rw [iteratedFDeriv_succ_apply_right]
    let d := Module.Basis.finTwoProd ℝ (a (Fin.last n))
    let g : Plane → V := fun y => fderiv ℝ v y d
    have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
      (ContinuousLinearMap.apply ℝ V d).contDiff.comp (hv.fderiv_right (by simp))
    have he := (ContinuousLinearMap.apply ℝ V d).iteratedFDeriv_comp_left (x := x)
      (contDiff_infty.mp (hv.fderiv_right (by simp)) n).contDiffAt le_rfl
    have hev := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) V =>
      T (fun i => Module.Basis.finTwoProd ℝ (a (Fin.castSucc i)))) he
    change iteratedFDeriv ℝ n g x (fun i => Module.Basis.finTwoProd ℝ (a (Fin.castSucc i))) =
      iteratedFDeriv ℝ n (fun y => fderiv ℝ v y) x
        (fun i => Module.Basis.finTwoProd ℝ (a (Fin.castSucc i))) d at hev
    change iteratedFDeriv ℝ n (fun y => fderiv ℝ v y) x
      (fun i => Module.Basis.finTwoProd ℝ (a (Fin.castSucc i))) d = _
    rw [← hev, ih g hg]
    simp only [reversedCoordinates, List.map_cons, directionalWord]
    congr 2
    funext y
    simp only [g, d, basis_eq_coordinateDirection]

theorem directionalWord_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (v : Plane → V) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (ds : List Plane) :
    directionalWord ds (fun x => L (v x)) = fun x => L (directionalWord ds v x) := by
  induction ds generalizing v with
  | nil => rfl
  | cons d ds ih =>
    have hd : (fun x => fderiv ℝ (fun y => L (v y)) x d) =
        fun x => L (fderiv ℝ v x d) := by
      funext x
      exact congrArg (fun A : Plane →L[ℝ] W => A d)
        (L.hasFDerivAt.comp x ((hv.differentiable (by simp)) x).hasFDerivAt).fderiv
    simp only [directionalWord]
    rw [hd]
    exact ih _ ((ContinuousLinearMap.apply ℝ V d).contDiff.comp
      (hv.fderiv_right (by simp)))

theorem directionalWord_eq_planarWord (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (js : List (Fin 2)) :
    directionalWord (js.map DistributionAffine2D.coordinateDirection) v =
      DerivativeEnergyCancellation.planarWord v js := by
  funext x
  apply Prod.ext
  · exact congrFun (directionalWord_clm (ContinuousLinearMap.fst ℝ ℝ ℝ) v hv
      (js.map DistributionAffine2D.coordinateDirection)).symm x
  · exact congrFun (directionalWord_clm (ContinuousLinearMap.snd ℝ ℝ ℝ) v hv
      (js.map DistributionAffine2D.coordinateDirection)).symm x

theorem plane_norm_sq_le_energy (z : Plane) : ‖z‖ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |z.2| |z.1| with h | h
  · rw [max_eq_left h, sq_abs]
    linarith [sq_nonneg z.2]
  · rw [max_eq_right h, sq_abs]
    linarith [sq_nonneg z.1]

end FlowAnalysis.PlaneTensorCoordinates
