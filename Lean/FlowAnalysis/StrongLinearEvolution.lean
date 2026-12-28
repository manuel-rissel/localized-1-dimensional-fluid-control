module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearEvolution

@[expose] public section

/-!
# Peano--Baker evolution for strongly continuous operator coefficients

The coefficient is only assumed continuous after evaluation at each fixed vector.
No continuity in the operator norm is required. A uniform operator bound makes
its evaluation along every continuous vector curve continuous. The actual
iterated-integral series from `LinearEvolution` consequently solves the ODE.

All existence, initial values and estimates below are conclusions about that
series. In particular no solution curve is supplied as an input. These results
are suitable for bounded coefficients obtained by conjugating nonlocal terms
with a strongly continuous transport group.
-/

open Set MeasureTheory Filter
open scoped Topology Interval Nat

namespace FlowAnalysis.StrongLinearEvolution

noncomputable section

section Evaluation

variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniformly bounded strongly continuous operators can be evaluated along a
continuous vector curve. The coefficient need not be norm continuous. -/
theorem continuous_apply (A : X → E →L[ℝ] F)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hbound : ∀ t, ‖A t‖ ≤ M) (f : X → E) (hf : Continuous f) :
    Continuous (fun t => A t (f t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hsmall : Tendsto (fun s => A s (f s - f t)) (𝓝 t) (𝓝 0) := by
    apply squeeze_zero_norm
      (fun s => ((A s).le_opNorm (f s - f t)).trans
        (mul_le_mul_of_nonneg_right (hbound s) (norm_nonneg _)))
    have hz : Tendsto (fun s => f s - f t) (𝓝 t) (𝓝 0) := by
      simpa using (hf.tendsto t).sub_const (f t)
    simpa using hz.norm.const_mul M
  have h := hsmall.add ((hA (f t)).continuousAt.tendsto)
  simpa only [ContinuousAt, map_sub, sub_add_cancel, zero_add] using h

/-- The same argument gives joint continuity of the evaluation map itself. -/
theorem continuous_uncurry (A : X → E →L[ℝ] F)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hbound : ∀ t, ‖A t‖ ≤ M) :
    Continuous (fun p : X × E => A p.1 p.2) :=
  continuous_apply (fun p : X × E => A p.1)
    (fun x => (hA x).comp continuous_fst) M
    (fun p => hbound p.1) Prod.snd continuous_snd

/-- Strong continuity on a dense family extends to each vector when the
operator norms are bounded on a neighborhood of the parameter. -/
theorem continuousAt_of_dense (A : X → E →L[ℝ] F)
    {D : Type*} (d : D → E) (hdense : DenseRange d) (p : X)
    (hA : ∀ y, ContinuousAt (fun q => A q (d y)) p)
    (M : ℝ) (hbound : ∀ᶠ q in 𝓝 p, ‖A q‖ ≤ M) (x : E) :
    ContinuousAt (fun q => A q x) p := by
  have hp : ‖A p‖ ≤ M := hbound.self_of_nhds
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨y, hy⟩ := hdense.exists_dist_lt x
    (show 0 < ε / (3 * (M + 1)) by positivity)
  have herr : M * dist x (d y) < ε / 3 := by
    have hy' := (lt_div_iff₀ (show 0 < 3 * (M + 1) by positivity)).mp hy
    have hd := dist_nonneg (x := x) (y := d y)
    nlinarith
  have hmiddle := Metric.continuousAt_iff'.mp (hA y) (ε / 3) (by positivity)
  filter_upwards [hbound, hmiddle] with q hq hmid
  have hleft : dist (A q x) (A q (d y)) < ε / 3 :=
    ((A q).dist_le_opNorm x (d y)).trans_lt
      ((mul_le_mul_of_nonneg_right hq dist_nonneg).trans_lt herr)
  have hright : dist (A p (d y)) (A p x) < ε / 3 := by
    rw [dist_comm]
    exact ((A p).dist_le_opNorm x (d y)).trans_lt
      ((mul_le_mul_of_nonneg_right hp dist_nonneg).trans_lt herr)
  have htri := dist_triangle4 (A q x) (A q (d y)) (A p (d y)) (A p x)
  linarith

/-- A locally bounded operator family is strongly continuous if it is so on
a dense family. The bound may depend on the parameter neighborhood. -/
theorem continuous_of_dense_locally_bounded (A : X → E →L[ℝ] F)
    {D : Type*} (d : D → E) (hdense : DenseRange d)
    (hA : ∀ y, Continuous (fun q => A q (d y)))
    (hbound : ∀ p, ∃ M : ℝ, ∀ᶠ q in 𝓝 p, ‖A q‖ ≤ M) (x : E) :
    Continuous (fun q => A q x) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨M, hM⟩ := hbound p
  exact continuousAt_of_dense A d hdense p (fun y => (hA y).continuousAt) M hM x

/-- The uniformly bounded version of dense-family strong continuity. -/
theorem continuous_of_dense_bounded (A : X → E →L[ℝ] F)
    {D : Type*} (d : D → E) (hdense : DenseRange d)
    (hA : ∀ y, Continuous (fun q => A q (d y)))
    (M : ℝ) (hbound : ∀ q, ‖A q‖ ≤ M) (x : E) :
    Continuous (fun q => A q x) :=
  continuous_of_dense_locally_bounded A d hdense hA
    (fun _ => ⟨M, Eventually.of_forall hbound⟩) x

end Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open LinearEvolution (term solution term_norm_le term_summable term_succ_initial solution_initial
  solution_unique solution_norm_le)

/-- Every actual Volterra term is continuous under strong continuity. -/
theorem term_continuous (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hbound : ∀ t, ‖A t‖ ≤ M) (x₀ : E) (n : ℕ) :
    Continuous (term A x₀ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun s => A s (term A x₀ n s)) :=
      continuous_apply A hA M hbound _ ih
    exact continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

/-- The derivative of the actual next Volterra term is its integrand. -/
theorem term_succ_hasDerivAt (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hbound : ∀ t, ‖A t‖ ≤ M)
    (x₀ : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (term A x₀ (n + 1)) (A t (term A x₀ n t)) t := by
  have hc := continuous_apply A hA M hbound _ (term_continuous A hA M hbound x₀ n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Actual termwise differentiation on a bounded open neighborhood gives
existence of the global linear ODE solution. -/
theorem solution_hasDerivAt (A : ℝ → E →L[ℝ] E) (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (x₀ : E) (t : ℝ) :
    HasDerivAt (solution A x₀) (A t (solution A x₀ t)) t := by
  let R := |t| + 1
  let u : ℕ → ℝ := fun n => M * ((M * R) ^ n / n.factorial * ‖x₀‖)
  have hR : 0 < R := by dsimp [R]; positivity
  have hu : Summable u :=
    ((Real.summable_pow_div_factorial (M * R)).mul_right ‖x₀‖).mul_left M
  have hd : ∀ n s, s ∈ Ioo (-R) R → ‖A s (term A x₀ n s)‖ ≤ u n := by
    intro n s hs
    have habs : |s| ≤ R := (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)
    calc
      ‖A s (term A x₀ n s)‖ ≤ ‖A s‖ * ‖term A x₀ n s‖ := (A s).le_opNorm _
      _ ≤ M * ((M * |s|) ^ n / n.factorial * ‖x₀‖) :=
        mul_le_mul (hbound s) (term_norm_le A M hM hbound x₀ n s) (norm_nonneg _) hM
      _ ≤ u n := by
        dsimp [u]
        gcongr
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have ht : t ∈ Ioo (-R) R := by
    dsimp [R]
    constructor
    · have := neg_abs_le t
      linarith
    · have := le_abs_self t
      linarith
  have hsum0 : Summable (fun n => term A x₀ (n + 1) 0) := by
    simpa only [term_succ_initial] using (summable_zero : Summable (fun _ : ℕ => (0 : E)))
  have hdseries := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected
    (fun n s _ => term_succ_hasDerivAt A hA M hbound x₀ n s) hd h0 hsum0 ht
  have hsum : solution A x₀ = fun s => x₀ + ∑' n, term A x₀ (n + 1) s := by
    funext s
    exact (term_summable A M hM hbound x₀ s).tsum_eq_zero_add
  have hmap : (∑' n, A t (term A x₀ n t)) = A t (solution A x₀ t) :=
    ((A t).map_tsum (term_summable A M hM hbound x₀ t)).symm
  have hh := (hasDerivAt_const t x₀).add hdseries
  change HasDerivAt (fun s => x₀ + ∑' n, term A x₀ (n + 1) s)
    (0 + ∑' n, A t (term A x₀ n t)) t at hh
  rw [← hsum] at hh
  simpa only [zero_add, hmap] using hh

theorem solution_continuous (A : ℝ → E →L[ℝ] E) (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (x₀ : E) :
    Continuous (solution A x₀) :=
  continuous_iff_continuousAt.mpr fun t =>
    (solution_hasDerivAt A hA M hM hbound x₀ t).continuousAt


/-- The derivative is continuous as a vector curve, although the coefficient
need not be continuous in the operator norm. -/
theorem solution_contDiff_one (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (x₀ : E) :
    ContDiff ℝ 1 (solution A x₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (solution_hasDerivAt A hA M hM hbound x₀ t).differentiableAt, ?_⟩
  have heq : deriv (solution A x₀) = fun t => A t (solution A x₀ t) :=
    funext fun t => (solution_hasDerivAt A hA M hM hbound x₀ t).deriv
  rw [heq]
  exact continuous_apply A hA M hbound _ (solution_continuous A hA M hM hbound x₀)

/-- Uniqueness proves exact addition in the initial datum. -/
theorem solution_add (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (x y : E) (t : ℝ) :
    solution A (x + y) t = solution A x t + solution A y t := by
  have heq := solution_unique A M hM hbound
    (solution A (x + y)) (fun s => solution A x s + solution A y s)
    (solution_hasDerivAt A hA M hM hbound (x + y))
    (fun s => by
      simpa only [map_add, Pi.add_def] using
        ((solution_hasDerivAt A hA M hM hbound x s).add
          (solution_hasDerivAt A hA M hM hbound y s)))
    (by simp)
  exact congrFun heq t

/-- Uniqueness proves exact real scalar linearity in the initial datum. -/
theorem solution_smul (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (c : ℝ) (x : E) (t : ℝ) :
    solution A (c • x) t = c • solution A x t := by
  have heq := solution_unique A M hM hbound
    (solution A (c • x)) (fun s => c • solution A x s)
    (solution_hasDerivAt A hA M hM hbound (c • x))
    (fun s => by simpa only [map_smul, Pi.smul_def] using
      (solution_hasDerivAt A hA M hM hbound x s).const_smul c)
    (by simp)
  exact congrFun heq t

/-- The actual initial-time translated series. -/
def solutionFrom (A : ℝ → E →L[ℝ] E) (t₀ : ℝ) (x₀ : E) (t : ℝ) : E :=
  solution (fun s => A (t₀ + s)) x₀ (t - t₀)

omit [CompleteSpace E] in
@[simp] theorem solutionFrom_initial (A : ℝ → E →L[ℝ] E) (t₀ : ℝ) (x₀ : E) :
    solutionFrom A t₀ x₀ t₀ = x₀ := by simp [solutionFrom]

/-- The shifted series solves the original equation at every real time. -/
theorem solutionFrom_hasDerivAt (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M)
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (solutionFrom A t₀ x₀) (A t (solutionFrom A t₀ x₀ t)) t := by
  have h := (solution_hasDerivAt (fun s => A (t₀ + s))
    (fun x => (hA x).comp (continuous_const.add continuous_id))
    M hM (fun s => hbound (t₀ + s)) x₀ (t - t₀)).scomp t
      ((hasDerivAt_id t).sub_const t₀)
  unfold solutionFrom
  simpa only [add_sub_cancel, one_smul, Function.comp_def, id_eq] using h

omit [CompleteSpace E] in
/-- The exponential estimate depends only on elapsed time. -/
theorem solutionFrom_norm_le (A : ℝ → E →L[ℝ] E)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M)
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    ‖solutionFrom A t₀ x₀ t‖ ≤ Real.exp (M * |t - t₀|) * ‖x₀‖ :=
  solution_norm_le (fun s => A (t₀ + s)) M hM (fun s => hbound (t₀ + s)) x₀ (t - t₀)

omit [CompleteSpace E] in
/-- Uniqueness holds at any specified initial time. -/
theorem solution_unique_from (A : ℝ → E →L[ℝ] E)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M)
    (f g : ℝ → E) (hf : ∀ t, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t, HasDerivAt g (A t (g t)) t) (t₀ : ℝ) (heq : f t₀ = g t₀) : f = g := by
  apply ODE_solution_unique_univ (K := ⟨M, hM⟩) (s := fun _ => Set.univ)
    (v := fun t x => A t x)
  · intro t
    apply ((A t).lipschitzWith.weaken ?_).lipschitzOnWith
    exact_mod_cast hbound t
  · exact fun t => ⟨hf t, mem_univ _⟩
  · exact fun t => ⟨hg t, mem_univ _⟩
  · exact heq

/-- Restarting the actual constructed solution at an intermediate time gives
exactly the original curve, on either side of that time. -/
theorem solutionFrom_cocycle (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M)
    (r s t : ℝ) (x : E) :
    solutionFrom A s (solutionFrom A r x s) t = solutionFrom A r x t := by
  have heq := solution_unique_from A M hM hbound
    (solutionFrom A s (solutionFrom A r x s)) (solutionFrom A r x)
    (solutionFrom_hasDerivAt A hA M hM hbound s _)
    (solutionFrom_hasDerivAt A hA M hM hbound r x) s (by simp)
  exact congrFun heq t

/-- The solution dependence on initial data is an actual bounded linear map. -/
def evolutionFrom (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (s t : ℝ) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => solutionFrom A s x t
      map_add' := fun x y => solution_add (fun r => A (s + r))
        (fun x => (hA x).comp (continuous_const.add continuous_id))
        M hM (fun r => hbound (s + r)) x y (t - s)
      map_smul' := fun c x => solution_smul (fun r => A (s + r))
        (fun x => (hA x).comp (continuous_const.add continuous_id))
        M hM (fun r => hbound (s + r)) c x (t - s) }
    (Real.exp (M * |t - s|)) (fun x => solutionFrom_norm_le A M hM hbound s x t)

@[simp] theorem evolutionFrom_apply (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (s t : ℝ) (x : E) :
    evolutionFrom A hA M hM hbound s t x = solutionFrom A s x t := rfl

@[simp] theorem evolutionFrom_initial (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (s : ℝ) :
    evolutionFrom A hA M hM hbound s s = ContinuousLinearMap.id ℝ E := by
  ext x
  exact solutionFrom_initial A s x

/-- The operator norm has the same exponential bound as the vector series. -/
theorem evolutionFrom_norm_le (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (s t : ℝ) :
    ‖evolutionFrom A hA M hM hbound s t‖ ≤ Real.exp (M * |t - s|) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  exact fun x => solutionFrom_norm_le A M hM hbound s x t

/-- The evolution is strongly differentiable in its final time. -/
theorem evolutionFrom_hasDerivAt (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (s t : ℝ) (x : E) :
    HasDerivAt (fun r => evolutionFrom A hA M hM hbound s r x)
      (A t (evolutionFrom A hA M hM hbound s t x)) t :=
  solutionFrom_hasDerivAt A hA M hM hbound s x t

/-- The genuine two-parameter evolution satisfies the cocycle identity. -/
theorem evolutionFrom_cocycle (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (r s t : ℝ) :
    (evolutionFrom A hA M hM hbound s t).comp
      (evolutionFrom A hA M hM hbound r s) = evolutionFrom A hA M hM hbound r t := by
  ext x
  exact solutionFrom_cocycle A hA M hM hbound r s t x

/-- Reversibility is proved from the cocycle, with no invertibility assumption. -/
theorem evolutionFrom_inverse_comp (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (s t : ℝ) :
    (evolutionFrom A hA M hM hbound t s).comp
      (evolutionFrom A hA M hM hbound s t) = ContinuousLinearMap.id ℝ E := by
  rw [evolutionFrom_cocycle, evolutionFrom_initial]

/-- The constructed reversible evolution as a continuous linear equivalence. -/
def evolutionEquiv (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (s t : ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse'
    (evolutionFrom A hA M hM hbound s t) (evolutionFrom A hA M hM hbound t s)
    (evolutionFrom_inverse_comp A hA M hM hbound t s)
    (evolutionFrom_inverse_comp A hA M hM hbound s t)

@[simp] theorem evolutionEquiv_apply (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (s t : ℝ) (x : E) :
    evolutionEquiv A hA M hM hbound s t x = solutionFrom A s x t := rfl

@[simp] theorem evolutionEquiv_symm_apply (A : ℝ → E →L[ℝ] E)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t, ‖A t‖ ≤ M) (s t : ℝ) (x : E) :
    (evolutionEquiv A hA M hM hbound s t).symm x = solutionFrom A t x s := rfl


/-- Strong continuity on a compact parameter set gives a uniform operator
bound by the Banach--Steinhaus theorem. This does not require norm continuity. -/
theorem exists_bound_on_compact {X : Type*} [TopologicalSpace X]
    (A : X → E →L[ℝ] E) (K : Set X) (hK : IsCompact K)
    (hA : ∀ x, ContinuousOn (fun t => A t x) K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ K, ‖A t‖ ≤ M := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun t : K => A t) (fun x => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hA x)
    exact ⟨C, fun t => hC t t.property⟩)
  exact ⟨max M 0, le_max_right _ _, fun t ht => (hM ⟨t, ht⟩).trans (le_max_left _ _)⟩

/-- Actual reversible evolution for a coefficient only strongly continuous on
a compact interval. Both extension and its norm bound are constructed. -/
theorem exists_evolution_on_interval (A : ℝ → E →L[ℝ] E)
    (a b : ℝ) (hab : a ≤ b)
    (hA : ∀ x, ContinuousOn (fun t => A t x) (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ U : ℝ → ℝ → E ≃L[ℝ] E,
      (∀ s, U s s = ContinuousLinearEquiv.refl ℝ E) ∧
      (∀ s t x, t ∈ Icc a b → HasDerivAt (fun r => U s r x) (A t (U s t x)) t) ∧
      (∀ r s t x, U s t (U r s x) = U r t x) ∧
      (∀ s t, ‖(U s t : E →L[ℝ] E)‖ ≤ Real.exp (M * |t - s|)) := by
  let Aext := fun t : ℝ => A (projIcc a b hab t)
  have hcont : ∀ x, Continuous (fun t => Aext t x) := fun x =>
    (continuousOn_iff_continuous_domRestrict.mp (hA x)).comp continuous_projIcc
  obtain ⟨M, hM, hbound⟩ := exists_bound_on_compact A (Icc a b) isCompact_Icc hA
  have hext : ∀ t, ‖Aext t‖ ≤ M := fun t => hbound _ (projIcc a b hab t).property
  refine ⟨M, hM, fun s t => evolutionEquiv Aext hcont M hM hext s t, ?_, ?_, ?_, ?_⟩
  · intro s
    ext x
    exact solutionFrom_initial Aext s x
  · intro s t x ht
    have h := solutionFrom_hasDerivAt Aext hcont M hM hext s x t
    have heq : Aext t = A t := by simp [Aext, projIcc_of_mem hab ht]
    simpa only [evolutionEquiv_apply, heq] using h
  · intro r s t x
    exact solutionFrom_cocycle Aext hcont M hM hext r s t x
  · intro s t
    exact evolutionFrom_norm_le Aext hcont M hM hext s t

section Compatibility

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Intertwining of the input coefficients is inherited by their actual
constructed solutions. This is useful for compatibility across Sobolev orders. -/
theorem solutionFrom_intertwine
    (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] F)
    (hA : ∀ x, Continuous (fun t => A t x))
    (hB : ∀ y, Continuous (fun t => B t y))
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hAbound : ∀ t, ‖A t‖ ≤ M) (hBbound : ∀ t, ‖B t‖ ≤ N)
    (L : E →L[ℝ] F) (hL : ∀ t x, L (A t x) = B t (L x))
    (s t : ℝ) (x : E) :
    L (solutionFrom A s x t) = solutionFrom B s (L x) t := by
  have hleft : ∀ r, HasDerivAt (fun q => L (solutionFrom A s x q))
      (B r (L (solutionFrom A s x r))) r := by
    intro r
    have h := L.hasFDerivAt.comp_hasDerivAt r
      (solutionFrom_hasDerivAt A hA M hM hAbound s x r)
    simpa only [hL, Function.comp_def] using h
  have heq := solution_unique_from B N hN hBbound
    (fun q => L (solutionFrom A s x q)) (solutionFrom B s (L x)) hleft
    (solutionFrom_hasDerivAt B hB N hN hBbound s (L x)) s (by simp)
  exact congrFun heq t

/-- The same compatibility stated directly for the bounded evolution maps. -/
theorem evolutionFrom_intertwine
    (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] F)
    (hA : ∀ x, Continuous (fun t => A t x))
    (hB : ∀ y, Continuous (fun t => B t y))
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hAbound : ∀ t, ‖A t‖ ≤ M) (hBbound : ∀ t, ‖B t‖ ≤ N)
    (L : E →L[ℝ] F) (hL : ∀ t x, L (A t x) = B t (L x))
    (s t : ℝ) :
    L.comp (evolutionFrom A hA M hM hAbound s t) =
      (evolutionFrom B hB N hN hBbound s t).comp L := by
  ext x
  exact solutionFrom_intertwine A B hA hB M N hM hN hAbound hBbound L hL s t x

end Compatibility

end
end FlowAnalysis.StrongLinearEvolution
