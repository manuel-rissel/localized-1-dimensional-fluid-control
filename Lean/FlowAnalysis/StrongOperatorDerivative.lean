module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.StrongLinearEvolution

@[expose] public section

/-!
# Differentiating strongly continuous operators applied to evolving data

The slope splits into the operator variation at a fixed input and the
operator applied to the input slope.  Strong continuity and a uniform
operator bound make the latter term converge.  No derivative or continuity
in operator norm is assumed, and input and output may be different normed
spaces.  In particular the statement allows a loss of Sobolev regularity.
-/

noncomputable section

namespace FlowAnalysis.StrongOperatorDerivative

open Filter Set
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- This identity holds even at the base point, with Lean's zero inverse convention. -/
theorem slope_apply (A : ℝ → E →L[ℝ] F) (f : ℝ → E) (t s : ℝ) :
    slope (fun r => A r (f r)) t s =
      slope (fun r => A r (f t)) t s + A s (slope f t s) := by
  simp only [slope_def_module, map_smul, map_sub, smul_sub]
  abel

/-- The strong-operator product rule needs only strong continuity, a uniform
bound, an input derivative, and the orbit derivative at the fixed input. -/
theorem hasDerivAt_apply (A : ℝ → E →L[ℝ] F)
    (hA : ∀ x, Continuous (fun t => A t x))
    (M : ℝ) (hbound : ∀ t, ‖A t‖ ≤ M)
    {f : ℝ → E} {f' : E} {a' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (ha : HasDerivAt (fun s => A s (f t)) a' t) :
    HasDerivAt (fun s => A s (f s)) (a' + A t f') t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have htime : Tendsto (fun s : ℝ => s) (𝓝[≠] t) (𝓝 t) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hpair := htime.prodMk_nhds (hasDerivAt_iff_tendsto_slope.mp hf)
  have hsecond := ((StrongLinearEvolution.continuous_uncurry A hA M hbound).tendsto
    (t, f')).comp hpair
  have hsum := (hasDerivAt_iff_tendsto_slope.mp ha).add hsecond
  have he : slope (fun s => A s (f s)) t =
      fun s => slope (fun r => A r (f t)) t s + A s (slope f t s) :=
    funext fun s => slope_apply A f t s
  rw [he]
  exact hsum

/-- A filter version of strong evaluation, allowing only an eventual bound. -/
theorem tendsto_apply {ι : Type*} {l : Filter ι}
    (A : ι → E →L[ℝ] F) (A₀ : E →L[ℝ] F)
    (hA : ∀ x, Tendsto (fun i => A i x) l (𝓝 (A₀ x)))
    (M : ℝ) (hbound : ∀ᶠ i in l, ‖A i‖ ≤ M)
    {f : ι → E} {f₀ : E} (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun i => A i (f i)) l (𝓝 (A₀ f₀)) := by
  have hsmall : Tendsto (fun i => A i (f i - f₀)) l (𝓝 0) := by
    apply squeeze_zero_norm'
      (hbound.mono fun i hi => ((A i).le_opNorm (f i - f₀)).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
    have hz : Tendsto (fun i => f i - f₀) l (𝓝 0) := by
      simpa only [sub_self] using hf.sub_const f₀
    simpa only [norm_zero, mul_zero] using hz.norm.const_mul M
  have h := hsmall.add (hA f₀)
  simpa only [map_sub, sub_add_cancel, zero_add] using h

/-- Local operator bounds are sufficient for the product derivative.
This version applies directly to a strongly continuous flow group. -/
theorem hasDerivAt_apply_of_local_bound (A : ℝ → E →L[ℝ] F) {t : ℝ}
    (hA : ∀ x, ContinuousAt (fun s => A s x) t)
    (M : ℝ) (hbound : ∀ᶠ s in 𝓝 t, ‖A s‖ ≤ M)
    {f : ℝ → E} {f' : E} {a' : F}
    (hf : HasDerivAt f f' t) (ha : HasDerivAt (fun s => A s (f t)) a' t) :
    HasDerivAt (fun s => A s (f s)) (a' + A t f') t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hsecond := tendsto_apply A (A t)
    (fun x => (hA x).tendsto.mono_left nhdsWithin_le_nhds)
    M (hbound.filter_mono nhdsWithin_le_nhds)
    (hasDerivAt_iff_tendsto_slope.mp hf)
  have hsum := (hasDerivAt_iff_tendsto_slope.mp ha).add hsecond
  have he : slope (fun s => A s (f s)) t =
      fun s => slope (fun r => A r (f t)) t s + A s (slope f t s) :=
    funext fun s => slope_apply A f t s
  rw [he]
  exact hsum

end FlowAnalysis.StrongOperatorDerivative
