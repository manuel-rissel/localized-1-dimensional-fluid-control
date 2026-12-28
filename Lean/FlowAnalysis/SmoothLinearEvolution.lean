module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearEvolutionParameter

@[expose] public section

/-!
# Smooth parameter dependence of the actual linear evolution

The variational equation is itself a linear equation on the Banach space
`V × (P →L[ℝ] V)`.  Its actual Peano--Baker terms provide the parameter
derivatives of the original terms.  Local factorial estimates justify
differentiating the infinite series.
-/

open Set MeasureTheory Filter
open scoped Topology Interval Nat

namespace FlowAnalysis.SmoothLinearEvolution

noncomputable section

universe u

variable {P V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

open LinearEvolution LinearEvolutionParameter

/-- The triangular variational coefficient acts on an actual value and its
actual parameter derivative. -/
def variationCoefficient (A : V →L[ℝ] V) (D : P →L[ℝ] V →L[ℝ] V) :
    (V × (P →L[ℝ] V)) →L[ℝ] (V × (P →L[ℝ] V)) :=
  (A.comp (ContinuousLinearMap.fst ℝ V (P →L[ℝ] V))).prod
    (((ContinuousLinearMap.compL ℝ P V V A).comp
      (ContinuousLinearMap.snd ℝ V (P →L[ℝ] V))) +
      D.flip.comp (ContinuousLinearMap.fst ℝ V (P →L[ℝ] V)))

omit [FiniteDimensional ℝ P] [CompleteSpace V] in
@[simp] theorem variationCoefficient_apply (A : V →L[ℝ] V) (D : P →L[ℝ] V →L[ℝ] V)
    (v : V × (P →L[ℝ] V)) :
    variationCoefficient A D v = (A v.1, A.comp v.2 + D.flip v.1) := rfl

omit [FiniteDimensional ℝ P] [CompleteSpace V] in
theorem variationCoefficient_contDiff {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} (A : X → V →L[ℝ] V) (D : X → P →L[ℝ] V →L[ℝ] V)
    (hA : ContDiff ℝ n A) (hD : ContDiff ℝ n D) :
    ContDiff ℝ n (fun x => variationCoefficient (A x) (D x)) := by
  have hfst := hA.clm_comp
    (contDiff_const : ContDiff ℝ n (fun _ : X => ContinuousLinearMap.fst ℝ V (P →L[ℝ] V)))
  have hcomp := ((ContinuousLinearMap.compL ℝ P V V).contDiff.comp hA).clm_comp
    (contDiff_const : ContDiff ℝ n (fun _ : X => ContinuousLinearMap.snd ℝ V (P →L[ℝ] V)))
  have hflipMap : ContDiff ℝ n (fun d : P →L[ℝ] V →L[ℝ] V => d.flip) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := P →L[ℝ] V →L[ℝ] V)
      (F := V →L[ℝ] P →L[ℝ] V)
      (ContinuousLinearMap.flipₗᵢ ℝ P V V).toContinuousLinearEquiv.toContinuousLinearMap
  have hflip := (hflipMap.comp hD).clm_comp (contDiff_const : ContDiff ℝ n
      (fun _ : X => ContinuousLinearMap.fst ℝ V (P →L[ℝ] V)))
  have hprod : ContDiff ℝ n (fun p :
      ((V × (P →L[ℝ] V)) →L[ℝ] V) × ((V × (P →L[ℝ] V)) →L[ℝ] P →L[ℝ] V) =>
      p.1.prod p.2) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := ((V × (P →L[ℝ] V)) →L[ℝ] V) ×
        ((V × (P →L[ℝ] V)) →L[ℝ] P →L[ℝ] V))
      (F := (V × (P →L[ℝ] V)) →L[ℝ] (V × (P →L[ℝ] V)))
      (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact hprod.comp (hfst.prodMk (hcomp.add hflip))

omit [FiniteDimensional ℝ P] [CompleteSpace V] in
theorem variationCoefficient_continuous {X : Type*} [TopologicalSpace X]
    (A : X → V →L[ℝ] V) (D : X → P →L[ℝ] V →L[ℝ] V)
    (hA : Continuous A) (hD : Continuous D) :
    Continuous (fun x => variationCoefficient (A x) (D x)) := by
  have hfst := hA.clm_comp
    (continuous_const : Continuous (fun _ : X => ContinuousLinearMap.fst ℝ V (P →L[ℝ] V)))
  have hcomp := ((ContinuousLinearMap.compL ℝ P V V).continuous.comp hA).clm_comp
    (continuous_const : Continuous (fun _ : X => ContinuousLinearMap.snd ℝ V (P →L[ℝ] V)))
  have hflip := ((ContinuousLinearMap.flipₗᵢ ℝ P V V).continuous.comp hD).clm_comp
    (continuous_const : Continuous (fun _ : X => ContinuousLinearMap.fst ℝ V (P →L[ℝ] V)))
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hfst.prodMk (hcomp.add hflip))

omit [FiniteDimensional ℝ P] in
/-- Projection onto the value coordinate commutes with every actual
variational iterated integral. -/
theorem variation_term_fst (A : ℝ → V →L[ℝ] V) (D : ℝ → P →L[ℝ] V →L[ℝ] V)
    (hA : Continuous A) (hD : Continuous D) (v : V) (d : P →L[ℝ] V)
    (n : ℕ) (t : ℝ) :
    (term (fun s => variationCoefficient (A s) (D s)) (v, d) n t).1 = term A v n t := by
  let B := fun s => variationCoefficient (A s) (D s)
  have hB : Continuous B := variationCoefficient_continuous A D hA hD
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have hc := hB.clm_apply (LinearEvolution.term_continuous B hB (v, d) n)
    change (ContinuousLinearMap.fst ℝ V (P →L[ℝ] V))
      (∫ s in (0 : ℝ)..t, B s (term B (v, d) n s)) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable 0 t)]
    apply intervalIntegral.integral_congr
    intro s _
    change A s (term B (v, d) n s).1 = A s (term A v n s)
    rw [ih]

/-- The actual parameter derivative of every Peano--Baker term is exactly
the derivative coordinate in the triangular variational series. -/
theorem term_parameter_hasFDerivAt
    (A : ℝ × P → V →L[ℝ] V) (D : ℝ × P → P →L[ℝ] V →L[ℝ] V)
    (x₀ : P → V) (d₀ : P → P →L[ℝ] V)
    (hA : Continuous A) (hD : Continuous D) (hx₀ : Continuous x₀) (hd₀ : Continuous d₀)
    (hAD : ∀ t x, HasFDerivAt (fun y => A (t, y)) (D (t, x)) x)
    (hxd : ∀ x, HasFDerivAt x₀ (d₀ x) x) (n : ℕ) (t : ℝ) (x : P) :
    HasFDerivAt (fun y => term (fun s => A (s, y)) (x₀ y) n t)
      (term (fun s => variationCoefficient (A (s, x)) (D (s, x))) (x₀ x, d₀ x) n t).2 x := by
  let B : ℝ × P → (V × (P →L[ℝ] V)) →L[ℝ] (V × (P →L[ℝ] V)) :=
    fun p => variationCoefficient (A p) (D p)
  have hB : Continuous B := variationCoefficient_continuous A D hA hD
  induction n generalizing t x with
  | zero => exact hxd x
  | succ n ih =>
    let T : ℝ × P → V := fun p => term (fun s => A (s, p.2)) (x₀ p.2) n p.1
    let S : ℝ × P → V × (P →L[ℝ] V) :=
      fun p => term (fun s => B (s, p.2)) (x₀ p.2, d₀ p.2) n p.1
    have hT : Continuous T := term_joint_continuous A hA x₀ hx₀ n
    have hS : Continuous S := term_joint_continuous B hB (fun y => (x₀ y, d₀ y))
      (hx₀.prodMk hd₀) n
    let F : P × ℝ → V := fun p => A (p.2, p.1) (T (p.2, p.1))
    let J : P × ℝ → P →L[ℝ] V := fun p =>
      (A (p.2, p.1)).comp (S (p.2, p.1)).2 + (D (p.2, p.1)).flip (T (p.2, p.1))
    have hF : Continuous F := (hA.comp continuous_swap).clm_apply (hT.comp continuous_swap)
    have hJ : Continuous J :=
      ((hA.comp continuous_swap).clm_comp ((hS.comp continuous_swap).snd)).add
        (((ContinuousLinearMap.flipₗᵢ ℝ P V V).continuous.comp
          (hD.comp continuous_swap)).clm_apply (hT.comp continuous_swap))
    have hdF : ∀ y s, HasFDerivAt (fun z => F (z, s)) (J (y, s)) y := by
      intro y s
      exact (hAD s y).clm_apply (ih s y)
    have hd := SmoothParametricIntegral.hasFDerivAt_intervalIntegral F J hF hJ hdF 0 t x
    have hi : IntervalIntegrable (fun s => B (s, x) (S (s, x))) volume 0 t :=
      ((hB.comp (continuous_id.prodMk continuous_const)).clm_apply
        (hS.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 t
    have heq : (∫ s in (0 : ℝ)..t, J (x, s)) =
        (term (fun s => B (s, x)) (x₀ x, d₀ x) (n + 1) t).2 := by
      change (∫ s in (0 : ℝ)..t, J (x, s)) =
        ContinuousLinearMap.snd ℝ V (P →L[ℝ] V) (∫ s in (0 : ℝ)..t, B (s, x) (S (s, x)))
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
      apply intervalIntegral.integral_congr
      intro s _
      change (A (s, x)).comp (S (s, x)).2 + (D (s, x)).flip (T (s, x)) =
        (A (s, x)).comp (S (s, x)).2 + (D (s, x)).flip (S (s, x)).1
      rw [variation_term_fst (fun r => A (r, x)) (fun r => D (r, x))
        (hA.comp (continuous_id.prodMk continuous_const))
        (hD.comp (continuous_id.prodMk continuous_const))]
    rw [heq] at hd
    exact hd

/-- Termwise differentiation is justified by the same factorial estimate
applied to the larger variational equation.  Compactness supplies a common
bound for its coefficient and initial data on a parameter ball. -/
theorem solution_parameter_hasFDerivAt
    (A : ℝ × P → V →L[ℝ] V) (D : ℝ × P → P →L[ℝ] V →L[ℝ] V)
    (x₀ : P → V) (d₀ : P → P →L[ℝ] V)
    (hA : Continuous A) (hD : Continuous D) (hx₀ : Continuous x₀) (hd₀ : Continuous d₀)
    (hAD : ∀ t x, HasFDerivAt (fun y => A (t, y)) (D (t, x)) x)
    (hxd : ∀ x, HasFDerivAt x₀ (d₀ x) x) (t : ℝ) (x : P) :
    HasFDerivAt (fun y => solution (fun s => A (s, y)) (x₀ y) t)
      (solution (fun s => variationCoefficient (A (s, x)) (D (s, x))) (x₀ x, d₀ x) t).2 x := by
  let B : ℝ × P → (V × (P →L[ℝ] V)) →L[ℝ] (V × (P →L[ℝ] V)) :=
    fun p => variationCoefficient (A p) (D p)
  have hB : Continuous B := variationCoefficient_continuous A D hA hD
  let z₀ : P → V × (P →L[ℝ] V) := fun y => (x₀ y, d₀ y)
  have hz₀ : Continuous z₀ := hx₀.prodMk hd₀
  obtain ⟨M, hM⟩ := ((isCompact_Icc : IsCompact (Icc (-|t|) |t|)).prod
    (isCompact_closedBall x 1)).exists_bound_of_continuousOn (f := B) hB.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn (f := z₀) hz₀.continuousOn
  have hxball : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self (by norm_num)
  have hMn : 0 ≤ M := (norm_nonneg (B (0, x))).trans
    (hM (0, x) ⟨⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩, hxball⟩)
  have hCn : 0 ≤ C := (norm_nonneg (z₀ x)).trans (hC x hxball)
  let u : ℕ → ℝ := fun n => (M * |t|) ^ n / n.factorial * C
  have hu : Summable u := (Real.summable_pow_div_factorial (M * |t|)).mul_right C
  have hdb : ∀ n y, y ∈ Metric.ball x 1 →
      ‖(term (fun s => B (s, y)) (z₀ y) n t).2‖ ≤ u n := by
    intro n y hy
    have hyc : y ∈ Metric.closedBall x 1 := Metric.ball_subset_closedBall hy
    calc
      ‖(term (fun s => B (s, y)) (z₀ y) n t).2‖ ≤
          ‖term (fun s => B (s, y)) (z₀ y) n t‖ := norm_snd_le _
      _ ≤ (M * |t|) ^ n / n.factorial * ‖z₀ y‖ :=
        term_norm_le_on_interval _ M |t| hMn (abs_nonneg t)
          (fun s hs => hM (s, y) ⟨abs_le.mp hs, hyc⟩) _ n t le_rfl
      _ ≤ u n := by
        dsimp [u]
        exact mul_le_mul_of_nonneg_left (hC y hyc) (by positivity)
  have hs := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball x (1 : ℝ)).isPreconnected
    (fun n y _ => term_parameter_hasFDerivAt A D x₀ d₀ hA hD hx₀ hd₀ hAD hxd n t y)
    hdb (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
    (term_summable_of_continuous (fun s => A (s, x))
      (hA.comp (continuous_id.prodMk continuous_const)) (x₀ x) t)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
  have hmap := (ContinuousLinearMap.snd ℝ V (P →L[ℝ] V)).map_tsum
    (term_summable_of_continuous (fun s => B (s, x))
      (hB.comp (continuous_id.prodMk continuous_const)) (z₀ x) t)
  change (solution (fun s => B (s, x)) (z₀ x) t).2 =
    ∑' n, (term (fun s => B (s, x)) (z₀ x) n t).2 at hmap
  rw [← hmap] at hs
  exact hs

/-- The parameter derivative of the coefficient is the relevant part of
its genuine joint Fréchet derivative. -/
def coefficientDerivative (A : ℝ × P → V →L[ℝ] V) (p : ℝ × P) :
    P →L[ℝ] V →L[ℝ] V :=
  (fderiv ℝ A p).comp (ContinuousLinearMap.inr ℝ ℝ P)

omit [FiniteDimensional ℝ P] [CompleteSpace V] in
theorem coefficientDerivative_contDiff (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ContDiff ℝ (⊤ : ℕ∞) (coefficientDerivative A) :=
  (hA.fderiv_right (by simp)).clm_comp contDiff_const

omit [FiniteDimensional ℝ P] [CompleteSpace V] in
theorem coefficientDerivative_hasFDerivAt (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (t : ℝ) (x : P) :
    HasFDerivAt (fun y => A (t, y)) (coefficientDerivative A (t, x)) x :=
  ((hA.differentiable (by simp)) (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))

omit [FiniteDimensional ℝ P] [CompleteSpace V] in
theorem coefficientDerivative_contDiff_of_order (n : ℕ) (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ (n + 1) A) :
    ContDiff ℝ n (coefficientDerivative A) :=
  (hA.fderiv_right (le_refl _)).clm_comp contDiff_const

omit [FiniteDimensional ℝ P] [CompleteSpace V] in
theorem coefficientDerivative_hasFDerivAt_of_differentiable
    (A : ℝ × P → V →L[ℝ] V) (hA : Differentiable ℝ A) (t : ℝ) (x : P) :
    HasFDerivAt (fun y => A (t, y)) (coefficientDerivative A (t, x)) x :=
  (hA (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))

/-- The induction uses the same already constructed evolution on a larger
Banach space.  No regularity of the desired solution family is an input. -/
theorem solution_parameter_contDiff (n : ℕ) (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ n A) (x₀ : P → V)
    (hx₀ : ContDiff ℝ n x₀) (t : ℝ) :
    ContDiff ℝ n (fun x => solution (fun s => A (s, x)) (x₀ x) t) := by
  induction n generalizing V with
  | zero =>
    exact contDiff_zero.mpr ((solution_joint_continuous A hA.continuous x₀ hx₀.continuous).comp
      (continuous_const.prodMk continuous_id))
  | succ n ih =>
    let D := coefficientDerivative A
    have hD : ContDiff ℝ n D := coefficientDerivative_contDiff_of_order n A hA
    let d₀ := fderiv ℝ x₀
    have hd₀ : ContDiff ℝ n d₀ := hx₀.fderiv_right (le_refl _)
    let B : ℝ × P → (V × (P →L[ℝ] V)) →L[ℝ] (V × (P →L[ℝ] V)) :=
      fun p => variationCoefficient (A p) (D p)
    have hB : ContDiff ℝ n B := variationCoefficient_contDiff A D
      (hA.of_le (by exact_mod_cast Nat.le_succ n)) hD
    let z₀ : P → V × (P →L[ℝ] V) := fun x => (x₀ x, d₀ x)
    have hz₀ : ContDiff ℝ n z₀ := (hx₀.of_le (by exact_mod_cast Nat.le_succ n)).prodMk hd₀
    have hZ := ih B hB z₀ hz₀
    rw [show (↑(n + 1) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp]
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun x => (solution (fun s => B (s, x)) (z₀ x) t).2, hZ.snd, ?_⟩
    intro x
    exact solution_parameter_hasFDerivAt A D x₀ d₀ hA.continuous hD.continuous
      hx₀.continuous hd₀.continuous (coefficientDerivative_hasFDerivAt_of_differentiable A
        (hA.differentiable (by simp)))
      (fun y => ((hx₀.differentiable (by simp)) y).hasFDerivAt) t x

theorem solution_parameter_contDiff_infty (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (x₀ : P → V)
    (hx₀ : ContDiff ℝ (⊤ : ℕ∞) x₀) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => solution (fun s => A (s, x)) (x₀ x) t) :=
  contDiff_infty.mpr fun n => solution_parameter_contDiff n A
    (contDiff_infty.mp hA n) x₀ (contDiff_infty.mp hx₀ n) t

/-- Every finite order is preserved.  This form permits bootstrapping the
smoothness of a nonlinear flow from its variational equation. -/
theorem solution_joint_contDiff_of_order (n : ℕ) (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ n A) (x₀ : P → V) (hx₀ : ContDiff ℝ n x₀) :
    ContDiff ℝ n (fun p : ℝ × P => solution (fun s => A (s, p.2)) (x₀ p.2) p.1) := by
  let B : ℝ × (ℝ × P) → V →L[ℝ] V := fun q => q.2.1 • A (q.2.1 * q.1, q.2.2)
  have hB : ContDiff ℝ n B := contDiff_snd.fst.smul
    (hA.comp ((contDiff_snd.fst.mul contDiff_fst).prodMk contDiff_snd.snd))
  have hs := solution_parameter_contDiff n B hB (fun p : ℝ × P => x₀ p.2)
    (hx₀.comp contDiff_snd) 1
  convert hs using 1
  funext p
  simpa only [B, mul_one] using (solution_time_scale (fun s => A (s, p.2)) (x₀ p.2) p.1 1).symm

/-- Actual joint smoothness in time and every finite-dimensional parameter.
Rescaling time to the fixed endpoint one includes the observation time among
the parameters and also covers time zero and negative times. -/
theorem solution_joint_contDiff (A : ℝ × P → V →L[ℝ] V)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (x₀ : P → V)
    (hx₀ : ContDiff ℝ (⊤ : ℕ∞) x₀) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × P => solution (fun s => A (s, p.2)) (x₀ p.2) p.1) := by
  let B : ℝ × (ℝ × P) → V →L[ℝ] V := fun q => q.2.1 • A (q.2.1 * q.1, q.2.2)
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := contDiff_snd.fst.smul
    (hA.comp ((contDiff_snd.fst.mul contDiff_fst).prodMk contDiff_snd.snd))
  have hs := solution_parameter_contDiff_infty B hB (fun p : ℝ × P => x₀ p.2)
    (hx₀.comp contDiff_snd) 1
  convert hs using 1
  funext p
  simpa only [B, mul_one] using (solution_time_scale (fun s => A (s, p.2)) (x₀ p.2) p.1 1).symm

end

end FlowAnalysis.SmoothLinearEvolution
