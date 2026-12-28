module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous dependence for a Volterra fixed point

An exponential bound on the squared norm defines a closed invariant set
of paths. On that set a second exponential bound gives a common contracting
iterate for all parameters. We keep the ordinary uniform distance throughout,
so the argument needs no scalar multiplication on the range.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Filter
open scoped Topology NNReal

namespace Volterra

/-- A common contracting iterate gives fixed points continuous in the parameter.
The estimate compares the fixed point at a nearby parameter with a single
fixed test point. -/
private theorem parameter_fixed {P S : Type*} [TopologicalSpace P] [MetricSpace S]
    [CompleteSpace S] [Nonempty S] (g : P → S → S)
    (hc : ∀ u, Continuous fun p => g p u) (L : ℕ → ℝ≥0)
    (hl : ∀ n p, LipschitzWith (L n) (g p)^[n]) (hL : ∃ n, L n < 1) :
    ∃ u : P → S, Continuous u ∧ ∀ p, g p (u p) = u p := by
  have hgc : Continuous (fun x : P × S => g x.1 x.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ (L 1) (fun p => hl 1 p) hc
  have hi (x : S) (k : ℕ) : Continuous (fun p => (g p)^[k] x) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact hgc.comp (continuous_id.prodMk ih)
  obtain ⟨n, hn⟩ := hL
  have h (p : P) : ContractingWith (L n) (g p)^[n] := ⟨hn, hl n p⟩
  let u := fun p => (h p).fixedPoint ((g p)^[n])
  refine ⟨u, continuous_iff_continuousAt.mpr ?_, fun p => (h p).isFixedPt_fixedPoint_iterate⟩
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun q => dist_nonneg)
    (fun q => (dist_comm (u q) (u p)).le.trans ((h q).dist_fixedPoint_le (u p))) ?_
  have he : (g p)^[n] (u p) = u p := (h p).fixedPoint_isFixedPt
  simpa only [he, dist_self, zero_div] using
    ((tendsto_const_nhds (x := u p)).dist ((hi (u p) n).tendsto p)).div_const (1 - (L n : ℝ))

/-- Integrate an exponential majorant without dividing by its rate. This
also covers the constant majorant when the rate vanishes. -/
private theorem integral_exp_bound {T : ℝ} (hT : 0 ≤ T) {D k : ℝ} (hk : 0 ≤ k)
    {w : Icc (0 : ℝ) T → ℝ} (hw : Continuous w)
    (h : ∀ t, w t ≤ D * Real.exp (k * t.val)) (t : Icc (0 : ℝ) T) :
    k * (∫ s in Ioc (0 : ℝ) t.val, w (projIcc 0 T hT s)) ≤
      D * (Real.exp (k * t.val) - 1) := by
  have hm : (∫ s in Ioc (0 : ℝ) t.val, w (projIcc 0 T hT s)) ≤
      ∫ s in Ioc (0 : ℝ) t.val, D * Real.exp (k * s) := by
    apply setIntegral_mono_on (hw.comp continuous_projIcc).integrableOn_Ioc
      (Continuous.integrableOn_Ioc (by fun_prop)) measurableSet_Ioc
    intro s hs
    have hm : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.property.2⟩
    rw [Function.comp_apply, projIcc_of_mem hT hm]
    exact h ⟨s, hm⟩
  have hi : (∫ s in Ioc (0 : ℝ) t.val, k * Real.exp (k * s)) =
      Real.exp (k * t.val) - 1 := by
    rw [← intervalIntegral.integral_of_le t.property.1]
    have hd (s : ℝ) : HasDerivAt (fun r => Real.exp (k * r)) (k * Real.exp (k * s)) s := by
      simpa only [mul_one, mul_comm] using ((hasDerivAt_id' s).const_mul k).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, Real.exp_zero]
  refine (mul_le_mul_of_nonneg_left hm hk).trans_eq ?_
  rw [integral_const_mul, mul_left_comm, ← integral_const_mul, hi]

/-- On any invariant set with one common Volterra constant, the squared
Lipschitz constants of the iterates are bounded by a geometric sequence. -/
private theorem iter_lipschitz {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    {S : Set C(Icc (0 : ℝ) T, E)} (g : S → S) {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ (u v : S) (t : Icc (0 : ℝ) T),
      dist ((g u).val t) ((g v).val t) ^ 2 ≤ K * ∫ s in Ioc (0 : ℝ) t.val,
        dist (u.val (projIcc 0 T hT s)) (v.val (projIcc 0 T hT s)) ^ 2)
    (n : ℕ) :
    LipschitzWith ⟨√((1 / 2 : ℝ) ^ n * Real.exp (2 * K * T)), Real.sqrt_nonneg _⟩
      g^[n] := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  let D := fun i : ℕ => (1 / 2 : ℝ) ^ i * dist u v ^ 2
  have hD (i : ℕ) : 0 ≤ D i := by unfold D; positivity
  have hi (i : ℕ) (t : Icc (0 : ℝ) T) :
      dist ((g^[i] u).val t) ((g^[i] v).val t) ^ 2 ≤ D i * Real.exp (2 * K * t.val) := by
    induction i generalizing t with
    | zero =>
      have he := Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK) t.property.1)
      have hj : dist (u.val t) (v.val t) ≤ dist u v := ContinuousMap.dist_apply_le_dist t
      simp only [D, pow_zero, one_mul, Function.iterate_zero_apply]
      exact (pow_le_pow_left₀ dist_nonneg hj 2).trans (le_mul_of_one_le_right (sq_nonneg _) he)
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (hd _ _ t).trans ?_
      have h := integral_exp_bound hT (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK)
        (w := fun s => dist ((g^[i] u).val s) ((g^[i] v).val s) ^ 2)
        (((g^[i] u).val.continuous.dist (g^[i] v).val.continuous).pow 2) ih t
      rw [show D (i + 1) = D i / 2 by unfold D; rw [pow_succ]; ring]
      linarith only [h, hD i]
  change _ ≤ √((1 / 2 : ℝ) ^ n * Real.exp (2 * K * T)) * dist u v
  rw [Subtype.dist_eq]
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have hs : dist ((g^[n] u).val t) ((g^[n] v).val t) ^ 2 ≤
      ((1 / 2 : ℝ) ^ n * Real.exp (2 * K * T)) * dist u v ^ 2 := by
    refine (hi n t).trans ?_
    rw [mul_right_comm ((1 / 2 : ℝ) ^ n) (Real.exp (2 * K * T))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 (by positivity : 0 ≤ 2 * K))) (hD n)
  simpa only [Real.sqrt_mul (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n * Real.exp (2 * K * T)),
    Real.sqrt_sq dist_nonneg] using Real.le_sqrt_of_sq_le hs

end Volterra

/-- Continuous fixed points for causal path operators. The energy estimate
is global, but the difference estimate is only needed on bounded sets.
Continuity in the parameter is required for each fixed input path. -/
theorem volterra_fixed {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
    [CompleteSpace E] {T : ℝ} (hT : 0 < T)
    (f : P → C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E))
    (hc : ∀ u, Continuous fun p => f p u)
    (hb : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ p u (t : Icc (0 : ℝ) T),
      ‖f p u t‖ ^ 2 ≤ A + B * ∫ s in Ioc (0 : ℝ) t.val, ‖u (projIcc 0 T hT.le s)‖ ^ 2)
    (hd : ∀ R : ℝ, 0 ≤ R → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ∀ t : Icc (0 : ℝ) T, ‖f p u t - f p v t‖ ^ 2 ≤ C' * ∫ s in Ioc (0 : ℝ) t.val,
        ‖u (projIcc 0 T hT.le s) - v (projIcc 0 T hT.le s)‖ ^ 2) :
    ∃ u : P → C(Icc (0 : ℝ) T, E), Continuous u ∧ ∀ p, f p (u p) = u p := by
  obtain ⟨A, B, hA, hB, hb⟩ := hb
  let S := {u : C(Icc (0 : ℝ) T, E) | ∀ t, ‖u t‖ ^ 2 ≤ A * Real.exp (B * t.val)}
  have hs : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t =>
      isClosed_le ((continuous_eval_const t).norm.pow 2) continuous_const
  let : CompleteSpace S := hs.isComplete.completeSpace_coe
  let : Nonempty S := ⟨⟨0, fun t => by simp; positivity⟩⟩
  have hm (p : P) (u : S) : f p u.val ∈ S := by
    intro t
    refine (hb p u.val t).trans ?_
    have h := Volterra.integral_exp_bound hT.le hB (w := fun t => ‖u.val t‖ ^ 2)
      (u.val.continuous.norm.pow 2) u.property t
    linarith only [h]
  let g : P → S → S := fun p u => ⟨f p u.val, hm p u⟩
  have hg (u : S) : Continuous fun p => g p u :=
    (hc u.val).subtype_mk (fun p => hm p u)
  have hr (u : S) : ‖u.val‖ ≤ √(A * Real.exp (B * T)) := by
    apply (u.val.norm_le (Real.sqrt_nonneg _)).mpr
    intro t
    exact Real.le_sqrt_of_sq_le ((u.property t).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hB)) hA))
  obtain ⟨K, hK, hd⟩ := hd _ (Real.sqrt_nonneg (A * Real.exp (B * T)))
  let L : ℕ → ℝ≥0 := fun n =>
    ⟨√((1 / 2 : ℝ) ^ n * Real.exp (2 * K * T)), Real.sqrt_nonneg _⟩
  have hl (n : ℕ) (p : P) : LipschitzWith (L n) (g p)^[n] := by
    apply Volterra.iter_lipschitz hT.le (g p) hK _ n
    intro u v t
    simp only [dist_eq_norm]
    exact hd p u.val v.val (hr u) (hr v) t
  have hL : ∃ n, L n < 1 := by
    have hz : Tendsto (fun n => (L n : ℝ)) atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ => √((1 / 2 : ℝ) ^ n * Real.exp (2 * K * T))) atTop (𝓝 0)
      simpa only [zero_mul, Real.sqrt_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).mul_const (Real.exp (2 * K * T))).sqrt
    obtain ⟨n, hn⟩ := (hz.eventually_lt_const zero_lt_one).exists
    exact ⟨n, NNReal.coe_lt_one.mp hn⟩
  obtain ⟨u, hu, he⟩ := Volterra.parameter_fixed g hg L hl hL
  exact ⟨fun p => (u p).val, hu.subtype_val, fun p => congrArg Subtype.val (he p)⟩

end LocalizedBoundary
