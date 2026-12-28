module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DistributionAffine
public import FlowAnalysis.TestPrimitive2D
public import FlowAnalysis.TestMarginal

@[expose] public section

/-!
# A genuine compact-test divergence decomposition in the plane

Every smooth compact test of zero integral on an open rectangle is the sum
of the two coordinate derivatives of smooth compact tests on that same
rectangle. The construction removes the first-coordinate marginal using a
normalized bump, integrates the zero-marginal remainder in the first
coordinate, and integrates the remaining one-dimensional marginal in the
second coordinate. Smoothness and support of all primitives are proved.
-/

open Set MeasureTheory
open scoped Topology

namespace FlowAnalysis.TestDivergence

open FlowAnalysis.KillingRigidity FlowAnalysis.TestPrimitive
open FlowAnalysis.TestPrimitive2D FlowAnalysis.TestMarginal

abbrev Plane := ℝ × ℝ

set_option maxHeartbeats 800000 in
/-- A concrete divergence construction with support in the closed rectangle.
The later local-test version leaves a positive margin to the original boundary. -/
theorem exists_divergence_in_closed_rectangle {a b c d : ℝ} (hab : a < b)
    {φ : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo a b ×ˢ Ioo c d) (hz : (∫ p, φ p) = 0) :
    ∃ F G : Plane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F ∧ ContDiff ℝ (⊤ : ℕ∞) G ∧
      tsupport F ⊆ Icc a b ×ˢ Icc c d ∧ tsupport G ⊆ Icc a b ×ˢ Icc c d ∧
      ∀ p, fderiv ℝ F p (1, 0) + fderiv ℝ G p (0, 1) = φ p := by
  obtain ⟨ρ, hρone⟩ := FlowAnalysis.DistributionAffine.exists_normalized_local_test hab
  let m := marginal φ
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := marginal_contDiff hf hc
  have hms : tsupport m ⊆ Ioo c d := marginal_tsupport_subset_interval hf hc hs
  have hmzero : (∫ y, m y) = 0 := (integral_marginal hf hc).trans hz
  have hmsupport : Function.support m ⊆ Ioo c d := (subset_tsupport m).trans hms
  have hρsupport : Function.support (ρ : SchwartzMap ℝ ℝ) ⊆ Ioo a b :=
    (subset_tsupport _).trans ρ.property.2
  let r : Plane → ℝ := fun p => φ p - (ρ : SchwartzMap ℝ ℝ) p.1 * m p.2
  have hr : ContDiff ℝ (⊤ : ℕ∞) r :=
    hf.sub (((ρ : SchwartzMap ℝ ℝ).smooth ⊤).comp contDiff_fst |>.mul
      (hm.comp contDiff_snd))
  have hrs : Function.support r ⊆ Ioo a b ×ˢ Ioo c d := by
    intro p hp
    by_cases hφ : φ p = 0
    · have hprod : (ρ : SchwartzMap ℝ ℝ) p.1 * m p.2 ≠ 0 := by
        intro h
        exact hp (by simp [r, hφ, h])
      exact ⟨hρsupport (mul_ne_zero_iff.mp hprod).1,
        hmsupport (mul_ne_zero_iff.mp hprod).2⟩
    · exact hs (subset_tsupport _ hφ)
  have hrzero : ∀ y, (∫ x, r (x, y)) = 0 := by
    intro y
    change (∫ x, φ (x, y) - (ρ : SchwartzMap ℝ ℝ) x * m y) = 0
    rw [integral_sub (section_integrable hf hc y)
      ((ρ : SchwartzMap ℝ ℝ).integrable.mul_const (m y)), integral_mul_const]
    change m y - FlowAnalysis.DistributionAffine.integralFunctional (Ioo a b) ρ * m y = 0
    rw [hρone, one_mul, sub_self]
  have hrslice : ∀ y, Function.support (fun x => r (x, y)) ⊆ Ioo a b :=
    fun y x hx => (hrs hx).1
  let F := firstPrimitive a r
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := firstPrimitive_contDiff hr hrslice
  have hFs : tsupport F ⊆ Icc a b ×ˢ Icc c d :=
    firstPrimitive_tsupport_subset hrs hrzero
  let G : Plane → ℝ := fun p => (ρ : SchwartzMap ℝ ℝ) p.1 * primitive c m p.2
  have hG : ContDiff ℝ (⊤ : ℕ∞) G :=
    (((ρ : SchwartzMap ℝ ℝ).smooth ⊤).comp contDiff_fst).mul
      ((primitive_contDiff hm c).comp contDiff_snd)
  have hGs : tsupport G ⊆ Icc a b ×ˢ Icc c d := by
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro p hp
    have hprod := mul_ne_zero_iff.mp hp
    have hρ := hρsupport hprod.1
    exact ⟨⟨hρ.1.le, hρ.2.le⟩,
      primitive_tsupport_subset hmsupport hmzero (subset_tsupport _ hprod.2)⟩
  have hGderiv : ∀ p, fderiv ℝ G p (0, 1) = (ρ : SchwartzMap ℝ ℝ) p.1 * m p.2 := by
    intro p
    have hchain := ((hG.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have hprod := (hasDerivAt_const p.2 ((ρ : SchwartzMap ℝ ℝ) p.1)).mul
      (primitive_hasDerivAt hm.continuous c p.2)
    have hprod' : HasDerivAt (fun y => (ρ : SchwartzMap ℝ ℝ) p.1 * primitive c m y)
        ((ρ : SchwartzMap ℝ ℝ) p.1 * m p.2) p.2 := by
      simpa only [zero_mul, zero_add, Pi.mul_def] using hprod
    exact hchain.unique hprod'
  refine ⟨F, G, hF, hG, hFs, hGs, ?_⟩
  intro p
  rw [hGderiv, firstPrimitive_partial_first hr hrslice]
  exact sub_add_cancel _ _

/-- Compact support inside an open rectangle fits in a smaller rectangle. -/
theorem exists_inner_rectangle {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {K : Set Plane} (hK : IsCompact K) (hs : K ⊆ Ioo a b ×ˢ Ioo c d) :
    ∃ A B C D : ℝ,
      a < A ∧ A < B ∧ B < b ∧ c < C ∧ C < D ∧ D < d ∧
      K ⊆ Ioo A B ×ˢ Ioo C D := by
  have hx : Prod.fst '' K ⊆ Ioo a b := by
    rintro x ⟨p, hp, rfl⟩
    exact (hs hp).1
  have hy : Prod.snd '' K ⊆ Ioo c d := by
    rintro y ⟨p, hp, rfl⟩
    exact (hs hp).2
  obtain ⟨A, B, haA, hAB, hBb, hxs⟩ := exists_inner_interval hab (hK.image continuous_fst) hx
  obtain ⟨C, D, hcC, hCD, hDd, hys⟩ := exists_inner_interval hcd (hK.image continuous_snd) hy
  refine ⟨A, B, C, D, haA, hAB, hBb, hcC, hCD, hDd, fun p hp => ?_⟩
  exact ⟨hxs ⟨p, hp, rfl⟩, hys ⟨p, hp, rfl⟩⟩

/-- The divergence-range theorem on the actual local test space. There is no
assumed smoothing operator or representation theorem in its hypotheses. -/
theorem exists_local_test_divergence {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (φ : localTests (Ioo a b ×ˢ Ioo c d))
    (hz : (∫ p, (φ : SchwartzMap Plane ℝ) p) = 0) :
    ∃ F G : localTests (Ioo a b ×ˢ Ioo c d),
      testDerivative (Ioo a b ×ˢ Ioo c d) (1, 0) F +
        testDerivative (Ioo a b ×ˢ Ioo c d) (0, 1) G = φ := by
  obtain ⟨A, B, C, D, haA, hAB, hBb, hcC, hCD, hDd, hsmall⟩ :=
    exists_inner_rectangle hab hcd φ.property.1 φ.property.2
  obtain ⟨F, G, hF, hG, hFs, hGs, hdiv⟩ := exists_divergence_in_closed_rectangle hAB
    ((φ : SchwartzMap Plane ℝ).smooth ⊤) φ.property.1 hsmall hz
  have hbox : Icc A B ×ˢ Icc C D ⊆ Ioo a b ×ˢ Ioo c d := by
    intro p hp
    exact ⟨⟨haA.trans_le hp.1.1, hp.1.2.trans_lt hBb⟩,
      ⟨hcC.trans_le hp.2.1, hp.2.2.trans_lt hDd⟩⟩
  have hFc : HasCompactSupport F :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hFs
  have hGc : HasCompactSupport G :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hGs
  refine ⟨testOfSmoothCompact hF hFc (hFs.trans hbox),
    testOfSmoothCompact hG hGc (hGs.trans hbox), ?_⟩
  apply Subtype.ext
  ext p
  exact hdiv p

end FlowAnalysis.TestDivergence
