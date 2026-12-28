module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TestPrimitive

@[expose] public section

/-!
# Smooth compact primitives with a spatial parameter

Smoothness of the parameter-dependent interval integral is obtained by its
identity with convolution against the locally integrable Heaviside function.
Thus smoothness of a primitive is proved, rather than imposed as an extra
hypothesis on the desired distributional representation.
-/

open Set MeasureTheory
open scoped Topology Convolution

namespace FlowAnalysis.TestPrimitive2D

open FlowAnalysis.TestPrimitive

abbrev Plane := ℝ × ℝ

noncomputable def heaviside (x : ℝ) : ℝ := (Ici (0 : ℝ)).indicator (fun _ => 1) x

theorem heaviside_locallyIntegrable : LocallyIntegrable heaviside volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ici

theorem convolution_heaviside_eq_integral (g : ℝ → ℝ) (x : ℝ) :
    (g ⋆[ContinuousLinearMap.mul ℝ ℝ] heaviside) x = ∫ t in Iic x, g t := by
  rw [convolution_mul, ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases h : t ≤ x
  · simp [heaviside, h, sub_nonneg.mpr h]
  · simp [heaviside, h, not_le.mpr (sub_neg.mpr (lt_of_not_ge h))]

theorem primitive_eq_convolution_heaviside {g : ℝ → ℝ} {a b : ℝ}
    (hs : Function.support g ⊆ Ioo a b) (x : ℝ) :
    primitive a g x = (g ⋆[ContinuousLinearMap.mul ℝ ℝ] heaviside) x := by
  rw [convolution_heaviside_eq_integral]
  by_cases hax : a ≤ x
  · unfold primitive
    rw [intervalIntegral.integral_of_le hax, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : t ≤ x
    · by_cases hat : a < t
      · simp [ht, hat]
      · have hg : g t = 0 := by
          by_contra hn
          exact hat (hs hn).1
        simp only [Set.indicator_apply, mem_Ioc, mem_Iic, hg, ite_self]
    · simp [ht]
  · rw [primitive_eq_zero_left hs (le_of_not_ge hax)]
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    by_contra hn
    exact (not_lt_of_ge (ht.trans (le_of_not_ge hax))) (hs hn).1

noncomputable def paramPrimitive (a : ℝ) (f : Plane → ℝ) (q : Plane) : ℝ :=
  primitive a (fun t => f (q.1, t)) q.2

/-- Joint smoothness, including all derivatives in the spatial parameter. -/
theorem paramPrimitive_contDiff {f : Plane → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : ∀ y, Function.support (fun t => f (y, t)) ⊆ Ioo a b) :
    ContDiff ℝ (⊤ : ℕ∞) (paramPrimitive a f) := by
  have hconv := contDiffOn_convolution_left_with_param
    (𝕜 := ℝ) (μ := volume) (n := (⊤ : ℕ∞))
    (ContinuousLinearMap.mul ℝ ℝ) (s := (univ : Set ℝ)) (k := Icc a b)
    isOpen_univ isCompact_Icc
    (g := fun y t => f (y, t)) (fun y t _ ht => by
      by_contra hn
      exact ht ⟨(hs y hn).1.le, (hs y hn).2.le⟩)
    heaviside_locallyIntegrable hf.contDiffOn
  have heq : paramPrimitive a f =
      (fun q : Plane => ((fun t => f (q.1, t)) ⋆[ContinuousLinearMap.mul ℝ ℝ] heaviside) q.2) := by
    funext q
    exact primitive_eq_convolution_heaviside (hs q.1) q.2
  rw [heq, ← contDiffOn_univ]
  simpa only [univ_prod_univ] using hconv

theorem paramPrimitive_partial_second {f : Plane → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : ∀ y, Function.support (fun t => f (y, t)) ⊆ Ioo a b) (q : Plane) :
    fderiv ℝ (paramPrimitive a f) q (0, 1) = f q := by
  have hF := (paramPrimitive_contDiff hf hs).differentiable (by simp)
  have hchain := (hF q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have hprim := primitive_hasDerivAt (f := fun t => f (q.1, t))
    (hf.continuous.comp (continuous_const.prodMk continuous_id)) a q.2
  exact hchain.unique hprim

theorem paramPrimitive_tsupport_subset {f : Plane → ℝ} {a b c d : ℝ}
    (hs : Function.support f ⊆ Ioo c d ×ˢ Ioo a b)
    (hz : ∀ y, (∫ t, f (y, t)) = 0) :
    tsupport (paramPrimitive a f) ⊆ Icc c d ×ˢ Icc a b := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro q hq
  have hslice : Function.support (fun t => f (q.1, t)) ⊆ Ioo a b :=
    fun t ht => (hs (show (q.1, t) ∈ Function.support f from ht)).2
  have hy : q.1 ∈ Ioo c d := by
    by_contra h
    have hfun : (fun t => f (q.1, t)) = 0 := by
      funext t
      by_contra hn
      exact h (hs hn).1
    apply hq
    change intervalIntegral (fun t => f (q.1, t)) a q.2 volume = 0
    rw [hfun]
    exact intervalIntegral.integral_zero
  exact ⟨⟨hy.1.le, hy.2.le⟩,
    primitive_tsupport_subset hslice (hz q.1) (subset_tsupport _ hq)⟩

theorem paramPrimitive_hasCompactSupport {f : Plane → ℝ} {a b c d : ℝ}
    (hs : Function.support f ⊆ Ioo c d ×ˢ Ioo a b)
    (hz : ∀ y, (∫ t, f (y, t)) = 0) :
    HasCompactSupport (paramPrimitive a f) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
    (paramPrimitive_tsupport_subset hs hz)

noncomputable def firstPrimitive (a : ℝ) (f : Plane → ℝ) (q : Plane) : ℝ :=
  primitive a (fun t => f (t, q.2)) q.1

set_option maxHeartbeats 800000 in
theorem firstPrimitive_contDiff {f : Plane → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : ∀ y, Function.support (fun t => f (t, y)) ⊆ Ioo a b) :
    ContDiff ℝ (⊤ : ℕ∞) (firstPrimitive a f) := by
  have hswap : ContDiff ℝ (⊤ : ℕ∞) (fun q : Plane => (q.2, q.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hfswap : ContDiff ℝ (⊤ : ℕ∞) (fun q : Plane => f (q.2, q.1)) := hf.comp hswap
  have hp := paramPrimitive_contDiff (a := a) (b := b) hfswap hs
  have h := hp.comp hswap
  change ContDiff ℝ (⊤ : ℕ∞) (fun q : Plane =>
    paramPrimitive a (fun p : Plane => f (p.2, p.1)) (q.2, q.1)) at h
  exact h

theorem firstPrimitive_partial_first {f : Plane → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : ∀ y, Function.support (fun t => f (t, y)) ⊆ Ioo a b) (q : Plane) :
    fderiv ℝ (firstPrimitive a f) q (1, 0) = f q := by
  have hF := (firstPrimitive_contDiff hf hs).differentiable (by simp)
  have hchain := (hF q).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hprim := primitive_hasDerivAt (f := fun t => f (t, q.2))
    (hf.continuous.comp (continuous_id.prodMk continuous_const)) a q.1
  exact hchain.unique hprim

theorem firstPrimitive_tsupport_subset {f : Plane → ℝ} {a b c d : ℝ}
    (hs : Function.support f ⊆ Ioo a b ×ˢ Ioo c d)
    (hz : ∀ y, (∫ t, f (t, y)) = 0) :
    tsupport (firstPrimitive a f) ⊆ Icc a b ×ˢ Icc c d := by
  have hswap : Function.support (fun q : Plane => f (q.2, q.1)) ⊆ Ioo c d ×ˢ Ioo a b :=
    fun q hq => ⟨(hs hq).2, (hs hq).1⟩
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro q hq
  have h := paramPrimitive_tsupport_subset hswap hz
    (subset_tsupport _ (show (q.2, q.1) ∈
      Function.support (paramPrimitive a (fun p : Plane => f (p.2, p.1))) from hq))
  exact ⟨h.2, h.1⟩

theorem firstPrimitive_hasCompactSupport {f : Plane → ℝ} {a b c d : ℝ}
    (hs : Function.support f ⊆ Ioo a b ×ˢ Ioo c d)
    (hz : ∀ y, (∫ t, f (t, y)) = 0) :
    HasCompactSupport (firstPrimitive a f) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
    (firstPrimitive_tsupport_subset hs hz)

end FlowAnalysis.TestPrimitive2D
