module
public import Boundary.Hodge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cancellation of scalar transport

A tangent solenoidal velocity annihilates every Sobolev gradient. Apply
this identity to a primitive of the truncated scalar. The weak chain rule
is applicable because the primitive is Lipschitz. The original transport
integrand dominates the resulting products, so the truncation can be removed.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open MeasureTheory Filter Set Spatial SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Calculus
open scoped Topology InnerProductSpace NNReal

variable {Ω Γ : Set Plane}

/-- Test the weak divergence and normal trace with an arbitrary H¹ scalar. -/
theorem Domain.weak_gradient_skew (h : Domain Ω Γ) (U : X Ω) (v : Vec → ℝ) (G : Vec → Vec)
    (hv : MemLp v 2 (volume.restrict (region Ω))) (hG : MemLp G 2 (volume.restrict (region Ω)))
    (hd : ∀ j, HasWeakDerivativeOn (region Ω) [j] v (fun x => G x j)) :
    (∫ x in region Ω, ⟪val Ω U (vectorEquiv.symm x), G x⟫_ℝ) = 0 := by
  have hG' := hG.comp_measurePreserving (coord_volume h.isOpen)
  let W := hG'.toLp (G ∘ vectorEquiv)
  have he : ∀ᵐ x ∂volume.restrict (region Ω), W (vectorEquiv.symm x) = G x := by
    filter_upwards [(inverse_volume h.isOpen).quasiMeasurePreserving.ae_eq_comp
      hG'.coeFn_toLp] with x hx
    simpa only [Function.comp_apply, vectorEquiv.apply_symm_apply] using hx
  have hg : GradientLimit Ω W := by
    apply gradientLimit_of_euclid h.isOpen
    intro ε hε
    obtain ⟨q, hq, k, hk⟩ := atlas_density (region_open h.isOpen) (region_bounded h.bounded)
      h.graphBoundary v G hv hG hd ε hε
    refine ⟨q, hq, k, lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hk⟩
    filter_upwards [he] with x hx
    rw [hx]
    rfl
  obtain ⟨q, hq, k, ht⟩ := hg
  have hz : ⟪W, val Ω U⟫_ℝ = 0 :=
    tendsto_nhds_unique (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := val Ω U)))
      (tendsto_const_nhds.congr fun n => (val_mem Ω U (q n) (hq n) (k n)).symm)
  rw [real_inner_comm, L2.inner_def, ← (inverse_volume h.isOpen).integral_comp
    vectorEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding] at hz
  refine (integral_congr_ae ?_).trans hz
  filter_upwards [he] with x hx
  rw [hx]

private def clip (k : ℕ) := intervalTruncation (-(k:ℝ)) (k:ℝ)

private theorem clip_continuous (k : ℕ) : Continuous (clip k) :=
  (lipschitzWith_intervalTruncation (by simp)).continuous

private theorem clip_bound (k : ℕ) (x : ℝ) : ‖clip k x‖ ≤ (k:ℝ) := by
  rw [Real.norm_eq_abs, abs_le, clip, intervalTruncation_eq_min_max (by simp)]
  exact ⟨le_min (by simp) (le_max_left _ _), min_le_left _ _⟩

private theorem clip_norm (k : ℕ) (x : ℝ) : ‖clip k x‖ ≤ ‖x‖ := by
  have hL : LipschitzWith 1 (clip k) := lipschitzWith_intervalTruncation (by simp)
  have h₀ : clip k 0 = 0 := by rw [clip, intervalTruncation_eq_min_max (by simp)]; simp
  simpa [h₀] using hL.dist_le_mul x 0

private theorem clip_limit (x : ℝ) : Tendsto (fun k ↦ clip k x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|)] with k hk
  have hx := abs_lt.mp hk
  rw [clip, intervalTruncation_eq_min_max (by simp), max_eq_right hx.1.le, min_eq_right hx.2.le]

private theorem clip_primitive (k : ℕ) :
    ∃ F : ℝ → ℝ, LipschitzWith (k : ℝ≥0) F ∧ F 0 = 0 ∧ deriv F = clip k := by
  let F := fun t : ℝ ↦ ∫ r in (0:ℝ)..t, clip k r
  have hc := clip_continuous k
  have hd (t) : HasDerivAt F (clip k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ⟨F, lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hd t).differentiableAt) ?_,
    by simp [F], funext fun t ↦ (hd t).deriv⟩
  intro t
  rw [(hd t).deriv, ← NNReal.coe_le_coe, NNReal.coe_natCast]
  exact clip_bound _ _

/-- The transport of a scalar by a solenoidal velocity makes no contribution
to its quadratic energy whenever the product is integrable. -/
theorem Domain.scalar_skew (h : Domain Ω Γ) (U : X Ω) (v : Vec → ℝ) (G : Vec → Vec)
    (hv : MemLp v 2 (volume.restrict (region Ω))) (hG : MemLp G 2 (volume.restrict (region Ω)))
    (hd : ∀ j, HasWeakDerivativeOn (region Ω) [j] v (fun x => G x j))
    (hi : Integrable (fun x => v x * ⟪val Ω U (vectorEquiv.symm x), G x⟫_ℝ)
      (volume.restrict (region Ω))) :
    (∫ x in region Ω, v x * ⟪val Ω U (vectorEquiv.symm x), G x⟫_ℝ) = 0 := by
  have hu : IsLocallyWkpOn 1 2 (region Ω) v := by
    intro V hV _ hsub
    have hs : V ⊆ region Ω := subset_closure.trans hsub
    have hm := Measure.restrict_mono_set volume hs
    obtain ⟨u, he, _⟩ := exists_of_weakGradient (hv.mono_measure hm) (hG.mono_measure hm)
      (fun j ↦ (hd j).mono hV.measurableSet hs)
    exact ⟨u, he⟩
  let A (x : Vec) := ⟪val Ω U (vectorEquiv.symm x), G x⟫_ℝ
  have hm (k : ℕ) := (clip_continuous k).comp_aestronglyMeasurable hv.aestronglyMeasurable
  have he (k : ℕ) : (∫ x in region Ω, clip k (v x) * A x) = 0 := by
    obtain ⟨F, hF, h₀, hF'⟩ := clip_primitive k
    have hg : MemLp (fun x ↦ clip k (v x) • G x) 2 (volume.restrict (region Ω)) := by
      apply hG.of_le_mul (c := (k : ℝ)) ((hm k).smul hG.aestronglyMeasurable)
      filter_upwards with x
      change ‖clip k (v x) • G x‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (clip_bound k _) (norm_nonneg _)
    have hw := h.weak_gradient_skew U (F ∘ v) _ (hF.comp_memLp h₀ hv) hg (fun j ↦ by
      simpa only [hF', PiLp.smul_apply, smul_eq_mul] using
        hu.hasWeakDerivativeOn_comp_lipschitz (region_open h.isOpen) hF j (hd j))
    simpa only [A, real_inner_smul_right] using hw
  have hmA : AEStronglyMeasurable A (volume.restrict (region Ω)) :=
    (velocity_memLp h.isOpen (val Ω U)).aestronglyMeasurable.inner hG.aestronglyMeasurable
  have ht := tendsto_integral_of_dominated_convergence (F := fun k x ↦ clip k (v x) * A x)
    (f := fun x ↦ v x * A x) _ (fun k ↦ (hm k).mul hmA) hi.norm
    (fun k ↦ Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (clip_norm k _) (norm_nonneg _))
    (Eventually.of_forall fun x ↦ (clip_limit (v x)).mul tendsto_const_nhds)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun k ↦ (he k).symm)

end LocalizedBoundary
