module
public import Boundary.TransportStability
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Volterra comparison with an integrable coefficient

Weight the squared distances of the successive iterates by powers of two.
Their finite maximum satisfies a single Grönwall inequality with coefficient
twice the given weight. The estimate is independent of the number of iterates,
so a sufficiently high iterate is a contraction in the uniform distance.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Filter
open scoped NNReal

/-- The maximum up to any finite index obeys the same integral comparison. -/
private theorem finite_comparison {T D : ℝ} {a : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (ha : IntegrableOn a (Icc 0 T)) (ha₀ : ∀ s, 0 ≤ a s)
    (hc : ∀ i, Continuous (w i)) (hn : ∀ i s, 0 ≤ w i s)
    (hD : 0 ≤ D) (h₀ : ∀ s, w 0 s ≤ D)
    (hstep : ∀ i, ∀ s ∈ Icc 0 T, w (i + 1) s ≤ ∫ r in Ioc 0 s, a r * w i r)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    w n t ≤ Real.exp (∫ r in Icc 0 T, a r) * D := by
  let q := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one w
  have hq : Continuous q := Continuous.finset_sup' _ fun i _ => hc i
  have hle (i : ℕ) (hi : i ≤ n) (s : ℝ) : w i s ≤ q s :=
    Finset.le_sup' w (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) s
  have hq₀ (s : ℝ) : 0 ≤ q s := (hn 0 s).trans (hle 0 (Nat.zero_le n) s)
  have hm : (∫ r in (0 : ℝ)..t, a r) ≤ ∫ r in Icc 0 T, a r := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_mono_set ha (Eventually.of_forall ha₀)
      (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
  refine (hle n le_rfl t).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hm) hD))
  refine gronwall_majorant hq.continuousOn ha (Eventually.of_forall ha₀) ?_ t ht
  intro s hs
  unfold q
  rw [Finset.sup'_apply, intervalIntegral.integral_of_le hs.1]
  apply Finset.sup'_le
  intro i hi
  cases i with
  | zero =>
    exact (h₀ s).trans (le_add_of_nonneg_right
      (integral_nonneg fun r => mul_nonneg (ha₀ r) (hq₀ r)))
  | succ i =>
    have hi' := Finset.mem_range.mp hi
    have sub : Ioc (0 : ℝ) s ⊆ Icc 0 T :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    refine (hstep i s hs).trans (le_add_of_nonneg_of_le hD ?_)
    exact setIntegral_mono_on
      ((ha.mul_continuousOn (hc i).continuousOn isCompact_Icc).mono_set sub)
      ((ha.mul_continuousOn hq.continuousOn isCompact_Icc).mono_set sub) measurableSet_Ioc
      (fun r _ => mul_le_mul_of_nonneg_left (hle i (by omega) r) (ha₀ r))

/-- A causal comparison with nonnegative integrable weight suffices for
a fixed point on the entire time interval. -/
theorem weighted_fixed {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) (f : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E))
    (g : ℝ → ℝ) (hg : IntegrableOn g (Icc 0 T)) (hn : ∀ t, 0 ≤ g t)
    (hd : ∀ u v (t : Icc (0 : ℝ) T), ‖f u t - f v t‖ ^ 2 ≤
      ∫ s in Ioc (0 : ℝ) t.val, g s *
        ‖u (projIcc 0 T hT.le s) - v (projIcc 0 T hT.le s)‖ ^ 2) :
    ∃ u, f u = u := by
  let a := fun s => 2 * g s
  have ha : IntegrableOn a (Icc 0 T) := hg.const_mul 2
  have ha₀ (s : ℝ) : 0 ≤ a s := mul_nonneg (by norm_num) (hn s)
  let M := Real.exp (∫ r in Icc 0 T, a r)
  obtain ⟨n, hM⟩ := pow_unbounded_of_one_lt (4 * M) (by norm_num : (1 : ℝ) < 2)
  have h : ContractingWith ⟨1 / 2, by norm_num⟩ f^[n] := by
    refine ⟨NNReal.coe_lt_one.mp (by change (1 : ℝ) / 2 < 1; norm_num),
      lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro u v
    let τ := projIcc 0 T hT.le
    let w (i : ℕ) (r : ℝ) := (2 : ℝ) ^ i * ‖f^[i] u (τ r) - f^[i] v (τ r)‖ ^ 2
    have hc (i : ℕ) : Continuous (w i) := by
      have hr : Continuous τ := continuous_projIcc
      exact continuous_const.mul ((((f^[i] u).continuous.comp hr).sub
        ((f^[i] v).continuous.comp hr)).norm.pow 2)
    have hw (i : ℕ) (r : ℝ) : 0 ≤ w i r := by unfold w; positivity
    have h₀ (r : ℝ) : w 0 r ≤ ‖u - v‖ ^ 2 := by
      simp only [w, pow_zero, one_mul, Function.iterate_zero_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) ((u - v).norm_coe_le_norm (τ r)) 2
    have hstep (i : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :
        w (i + 1) s ≤ ∫ r in Ioc 0 s, a r * w i r := by
      unfold w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show τ s = ⟨s, hs⟩ from projIcc_of_mem hT.le hs]
      refine (mul_le_mul_of_nonneg_left (hd (f^[i] u) (f^[i] v) ⟨s, hs⟩)
        (by positivity : (0 : ℝ) ≤ 2 ^ (i + 1))).trans_eq ?_
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      dsimp only [a, τ]
      rw [pow_succ]
      ring
    change _ ≤ (1 / 2 : ℝ) * dist u v
    rw [dist_eq_norm, dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    have hb := finite_comparison ha ha₀ hc hw (sq_nonneg _) h₀ hstep n t.val t.property
    unfold w at hb
    rw [show τ t.val = t from projIcc_of_mem hT.le t.property] at hb
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ n)
    rw [ContinuousMap.sub_apply]
    exact hb.trans (by
      change M * ‖u - v‖ ^ 2 ≤ _
      linarith only [mul_le_mul_of_nonneg_right hM.le (sq_nonneg ‖u - v‖)])
  exact ⟨h.fixedPoint _, h.isFixedPt_fixedPoint_iterate⟩

end LocalizedBoundary
