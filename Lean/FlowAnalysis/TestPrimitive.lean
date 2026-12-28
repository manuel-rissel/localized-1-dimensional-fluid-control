module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.KillingRigidity

@[expose] public section

/-!
# Compactly supported primitives of zero-integral tests

The primitive is an actual interval integral, its derivative is proved by the
fundamental theorem of calculus, and smoothness and support are conclusions.
These constructions are the local test-function step behind distributional
rigidity; no distributional representation theorem is assumed.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace FlowAnalysis.TestPrimitive

noncomputable def primitive (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in a..x, f t

theorem primitive_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (primitive a f) (f x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    deriv (primitive a f) = f := by
  funext x
  exact (primitive_hasDerivAt hf a x).deriv

theorem primitive_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (primitive a f) := by
  apply contDiff_infty_iff_deriv.mpr
  exact ⟨fun x => (primitive_hasDerivAt hf.continuous a x).differentiableAt,
    by simpa only [primitive_deriv hf.continuous a] using hf⟩

theorem primitive_eq_zero_left {f : ℝ → ℝ} {a b x : ℝ}
    (hs : Function.support f ⊆ Ioo a b) (hx : x ≤ a) : primitive a f x = 0 := by
  unfold primitive
  calc
    (∫ t in a..x, f t) = ∫ _ in a..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hx] at ht
      by_contra hn
      exact (not_lt_of_ge ht.2) (hs hn).1
    _ = 0 := by simp

theorem primitive_eq_integral_right {f : ℝ → ℝ} {a b x : ℝ}
    (hs : Function.support f ⊆ Ioo a b) (hx : b ≤ x) :
    primitive a f x = ∫ t, f t := by
  exact intervalIntegral.integral_eq_integral_of_support_subset (fun t ht =>
    ⟨(hs ht).1, (hs ht).2.le.trans hx⟩)

theorem primitive_tsupport_subset {f : ℝ → ℝ} {a b : ℝ}
    (hs : Function.support f ⊆ Ioo a b) (hzero : (∫ t, f t) = 0) :
    tsupport (primitive a f) ⊆ Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor
  · by_contra h
    exact hx (primitive_eq_zero_left hs (le_of_not_ge h))
  · by_contra h
    exact hx ((primitive_eq_integral_right hs (le_of_not_ge h)).trans hzero)

theorem primitive_hasCompactSupport {f : ℝ → ℝ} {a b : ℝ}
    (hs : Function.support f ⊆ Ioo a b) (hzero : (∫ t, f t) = 0) :
    HasCompactSupport (primitive a f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (primitive_tsupport_subset hs hzero)

/-- A compact set inside an open interval has strictly smaller closed-interval
bounds. This supplies room for the compact primitive without touching the
boundary of the original test domain. -/
theorem exists_inner_interval {a b : ℝ} (hab : a < b) {K : Set ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Ioo a b) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ K ⊆ Ioo c d := by
  by_cases hne : K.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne continuousOn_id
    obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne continuousOn_id
    have huv : u ≤ v := hmin hv
    refine ⟨(a + u) / 2, (v + b) / 2, ?_, ?_, ?_, ?_⟩
    · linarith [(hsub hu).1]
    · linarith [(hsub hu).1, (hsub hv).2]
    · linarith [(hsub hv).2]
    · intro x hx
      constructor
      · have hux : u ≤ x := hmin hx
        linarith [(hsub hu).1]
      · have hxv : x ≤ v := hmax hx
        linarith [(hsub hv).2]
  · refine ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, by linarith,
      by linarith, ?_⟩
    exact fun x hx => (hne ⟨x, hx⟩).elim

open FlowAnalysis.KillingRigidity

/-- Every genuine compact smooth test of zero integral on an interval is
the derivative of another genuine test supported in that same interval. -/
theorem exists_local_test_primitive {a b : ℝ} (hab : a < b)
    (φ : localTests (Ioo a b)) (hzero : (∫ x, (φ : SchwartzMap ℝ ℝ) x) = 0) :
    ∃ ψ : localTests (Ioo a b), testDerivative (Ioo a b) 1 ψ = φ := by
  obtain ⟨c, d, hac, hcd, hdb, hs⟩ := exists_inner_interval hab φ.property.1 φ.property.2
  have hsupport : Function.support (φ : SchwartzMap ℝ ℝ) ⊆ Ioo c d :=
    (subset_tsupport _).trans hs
  let F := primitive c (φ : SchwartzMap ℝ ℝ)
  have hFsmooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    primitive_contDiff ((φ : SchwartzMap ℝ ℝ).smooth ⊤) c
  have hFcompact : HasCompactSupport F := primitive_hasCompactSupport hsupport hzero
  have hFsupport : tsupport F ⊆ Ioo a b := by
    intro x hx
    have hbds := primitive_tsupport_subset hsupport hzero hx
    exact ⟨hac.trans_le hbds.1, hbds.2.trans_lt hdb⟩
  refine ⟨testOfSmoothCompact hFsmooth hFcompact hFsupport, ?_⟩
  apply Subtype.ext
  ext x
  change fderiv ℝ F x 1 = (φ : SchwartzMap ℝ ℝ) x
  exact (primitive_hasDerivAt (φ : SchwartzMap ℝ ℝ).continuous c x).deriv

end FlowAnalysis.TestPrimitive
