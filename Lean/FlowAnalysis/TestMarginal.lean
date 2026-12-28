module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Integrating out one variable of an actual smooth compact test

The marginal is an actual Lebesgue integral, not an independently specified
smooth function. Joint smoothness follows from the parameter-dependent
convolution theorem, with the constant function as the locally integrable
factor. Compact support is obtained by projecting the original compact
support. These facts support the planar compact-test divergence construction.
-/

open Set MeasureTheory
open scoped Topology Convolution

namespace FlowAnalysis.TestMarginal

abbrev Plane := ℝ × ℝ

noncomputable def marginal (φ : Plane → ℝ) (y : ℝ) : ℝ := ∫ x, φ (x, y)

theorem section_tsupport_subset {φ : Plane → ℝ} (hc : HasCompactSupport φ) (y : ℝ) :
    tsupport (fun x => φ (x, y)) ⊆ Prod.fst '' tsupport φ := by
  apply closure_minimal _ (hc.image continuous_fst).isClosed
  intro x hx
  exact ⟨(x, y), subset_tsupport φ hx, rfl⟩

theorem section_hasCompactSupport {φ : Plane → ℝ} (hc : HasCompactSupport φ) (y : ℝ) :
    HasCompactSupport (fun x => φ (x, y)) :=
  (hc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
    (section_tsupport_subset hc y)

theorem section_integrable {φ : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (y : ℝ) : Integrable (fun x => φ (x, y)) :=
  (hf.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (section_hasCompactSupport hc y)

theorem marginal_tsupport_subset {φ : Plane → ℝ} (_hf : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) : tsupport (marginal φ) ⊆ Prod.snd '' tsupport φ := by
  apply closure_minimal _ (hc.image continuous_snd).isClosed
  intro y hy
  by_contra hnot
  apply hy
  apply integral_eq_zero_of_ae
  filter_upwards [] with x
  by_contra hφ
  exact hnot ⟨(x, y), subset_tsupport φ hφ, rfl⟩

theorem marginal_hasCompactSupport {φ : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) : HasCompactSupport (marginal φ) :=
  (hc.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
    (marginal_tsupport_subset hf hc)

/-- Integrating a compact smooth function in one coordinate preserves every
order of differentiability in the remaining coordinate. -/
theorem marginal_contDiff {φ : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) : ContDiff ℝ (⊤ : ℕ∞) (marginal φ) := by
  let k : Set ℝ := Neg.neg '' (Prod.fst '' tsupport φ)
  have hk : IsCompact k := (hc.image continuous_fst).image continuous_neg
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun q : Plane => φ (-q.2, q.1)) :=
    hf.comp (contDiff_snd.neg.prodMk contDiff_fst)
  have hconv := contDiffOn_convolution_right_with_param_comp
    (𝕜 := ℝ) (μ := volume) (n := (⊤ : ℕ∞))
    (ContinuousLinearMap.mul ℝ ℝ) (s := (univ : Set ℝ))
    (v := fun _ : ℝ => (0 : ℝ)) contDiffOn_const isOpen_univ hk
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun y t => φ (-t, y))
    (fun y t _ ht => by
      by_contra hn
      apply ht
      exact ⟨-t, ⟨(-t, y), subset_tsupport φ hn, rfl⟩, neg_neg t⟩)
    (locallyIntegrable_const (1 : ℝ)) hg.contDiffOn
  rw [← contDiffOn_univ]
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∫ x, φ (x, y)) univ
  simpa only [convolution_mul, zero_sub, neg_neg, one_mul] using hconv

theorem marginal_integrable {φ : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) : Integrable (marginal φ) :=
  (marginal_contDiff hf hc).continuous.integrable_of_hasCompactSupport
    (marginal_hasCompactSupport hf hc)

/-- The total integral of the actual marginal is the total integral of the
original test, by Fubini with integrability derived from compact support. -/
theorem integral_marginal {φ : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) : (∫ y, marginal φ y) = ∫ q, φ q := by
  exact (integral_prod_symm φ (hf.continuous.integrable_of_hasCompactSupport hc)).symm

theorem marginal_tsupport_subset_interval {φ : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    {a b c d : ℝ} (hs : tsupport φ ⊆ Ioo a b ×ˢ Ioo c d) :
    tsupport (marginal φ) ⊆ Ioo c d := by
  intro y hy
  obtain ⟨q, hq, hqy⟩ := marginal_tsupport_subset hf hc hy
  simpa only [← hqy] using (hs hq).2

end FlowAnalysis.TestMarginal
