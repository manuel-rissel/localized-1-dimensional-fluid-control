module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# Passing actual time derivatives to a Banach-space limit

Uniform convergence of the derivatives and convergence at the initial
point determine the limit curve. The proof constructs its continuous
derivative's Bochner primitive, and controls the difference by the mean
value estimate. It includes both one-sided endpoints of the closed
interval and works with arbitrary nontrivial filters, in particular
directed finite Fourier cutoffs.
-/

noncomputable section

namespace FlowAnalysis.ClosedIntervalDerivativeLimit

open Set Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} {l : Filter ι} {a b : ℝ}

/-- A continuous extension of the desired derivative is integrated. On
the interval this is exactly the integral of the original derivative. -/
def primitive (hab : a ≤ b) (x₀ : E) (v : ℝ → E) (t : ℝ) : E :=
  x₀ + ∫ s in a..t, IccExtend hab (fun s : Icc a b => v s) s

omit [CompleteSpace E] in
@[simp] theorem primitive_initial (hab : a ≤ b) (x₀ : E) (v : ℝ → E) :
    primitive hab x₀ v a = x₀ := by
  simp only [primitive, intervalIntegral.integral_same, add_zero]

omit [CompleteSpace E] in
theorem primitive_eq_integral (hab : a ≤ b) (x₀ : E) (v : ℝ → E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    primitive hab x₀ v t = x₀ + ∫ s in a..t, v s := by
  unfold primitive
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc a b := by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  exact IccExtend_of_mem hab _ hs'

theorem primitive_hasDerivAt (hab : a ≤ b) (x₀ : E) {v : ℝ → E}
    (hv : ContinuousOn v (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (primitive hab x₀ v) (v t) t := by
  have hc : Continuous (IccExtend hab (fun s : Icc a b => v s)) :=
    hv.domRestrict.Icc_extend'
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable a t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  have he := IccExtend_of_mem hab (fun s : Icc a b => v s) ht
  change HasDerivAt (fun r => x₀ + ∫ s in a..r, IccExtend hab (fun s : Icc a b => v s) s) (v t) t
  simpa only [Pi.add_def, he, zero_add] using (hasDerivAt_const t x₀).add hd

/-- Actual derivative error controls the curve error, including endpoints. -/
theorem norm_sub_primitive_le (hab : a ≤ b) (x₀ : E) {v u u' : ℝ → E}
    (hv : ContinuousOn v (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    {η : ℝ} (hη : ∀ t ∈ Icc a b, ‖u' t - v t‖ ≤ η)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u t - primitive hab x₀ v t‖ ≤ ‖u a - x₀‖ + η * (t - a) := by
  have hdiff : ∀ s ∈ Icc a b, HasDerivWithinAt
      (fun r => u r - primitive hab x₀ v r) (u' s - v s) (Icc a b) s :=
    fun s hs => (hu s hs).sub (primitive_hasDerivAt hab x₀ hv hs).hasDerivWithinAt
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hdiff
    (fun s hs => hη s (Ico_subset_Icc_self hs)) t ht
  rw [primitive_initial] at hseg
  calc
    _ ≤ ‖(u t - primitive hab x₀ v t) - (u a - x₀)‖ + ‖u a - x₀‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ η * (t - a) + ‖u a - x₀‖ := add_le_add_left hseg _
    _ = _ := add_comm _ _

/-- Initial convergence and uniform derivative convergence give uniform
convergence to the actual Banach-valued primitive. -/
theorem tendstoUniformlyOn_primitive (hab : a ≤ b) (x₀ : E)
    {u u' : ι → ℝ → E} {v : ℝ → E}
    (hv : ContinuousOn v (Icc a b))
    (hu : ∀ᶠ i in l, ∀ t ∈ Icc a b, HasDerivWithinAt (u i) (u' i t) (Icc a b) t)
    (hi : Tendsto (fun i => u i a) l (𝓝 x₀))
    (hd : TendstoUniformlyOn u' v l (Icc a b)) :
    TendstoUniformlyOn u (primitive hab x₀ v) l (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (2 * (b - a + 1))
  have hlen : 0 < b - a + 1 := by linarith
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hlen)
  have hiε : ∀ᶠ i in l, ‖u i a - x₀‖ < ε / 2 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hi (ε / 2) (by positivity))
  have hdδ := Metric.tendstoUniformlyOn_iff.mp hd δ hδ
  filter_upwards [hu, hiε, hdδ] with i hui hii hdi
  intro t ht
  have hbound := norm_sub_primitive_le hab x₀ hv hui
    (fun s hs => (show ‖u' i s - v s‖ < δ by
      simpa only [dist_eq_norm, norm_sub_rev] using hdi s hs).le) ht
  have htime : δ * (t - a) < ε / 2 := by
    have heq : δ * (b - a + 1) = ε / 2 := by
      dsimp [δ]
      field_simp [ne_of_gt hlen]
    rw [← heq]
    exact mul_lt_mul_of_pos_left (by linarith [ht.2]) hδ
  rw [dist_comm, dist_eq_norm]
  exact hbound.trans_lt (by linarith)

/-- The limit inherits the actual derivative; no differentiability of the
limit curve is assumed. Only pointwise convergence of the curves is needed. -/
theorem hasDerivWithinAt_limit [NeBot l] (hab : a ≤ b)
    {u u' : ι → ℝ → E} {v g : ℝ → E}
    (hv : ContinuousOn v (Icc a b))
    (hu : ∀ᶠ i in l, ∀ t ∈ Icc a b, HasDerivWithinAt (u i) (u' i t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, Tendsto (fun i => u i t) l (𝓝 (g t)))
    (hd : TendstoUniformlyOn u' v l (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt g (v t) (Icc a b) t := by
  have huni := tendstoUniformlyOn_primitive hab (g a) hv hu (hg a ⟨le_rfl, hab⟩) hd
  have he : ∀ s ∈ Icc a b, g s = primitive hab (g a) v s :=
    fun s hs => tendsto_nhds_unique (hg s hs) (huni.tendsto_at hs)
  exact (primitive_hasDerivAt hab (g a) hv ht).hasDerivWithinAt.congr_of_mem he ht

theorem hasDerivAt_limit [NeBot l] (hab : a ≤ b)
    {u u' : ι → ℝ → E} {v g : ℝ → E}
    (hv : ContinuousOn v (Icc a b))
    (hu : ∀ᶠ i in l, ∀ t ∈ Icc a b, HasDerivWithinAt (u i) (u' i t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, Tendsto (fun i => u i t) l (𝓝 (g t)))
    (hd : TendstoUniformlyOn u' v l (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt g (v t) t :=
  (hasDerivWithinAt_limit hab hv hu hg hd (mem_Icc_of_Ioo ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- The initially given pointwise limit is in fact uniform on the full interval. -/
theorem tendstoUniformlyOn_limit [NeBot l] (hab : a ≤ b)
    {u u' : ι → ℝ → E} {v g : ℝ → E}
    (hv : ContinuousOn v (Icc a b))
    (hu : ∀ᶠ i in l, ∀ t ∈ Icc a b, HasDerivWithinAt (u i) (u' i t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, Tendsto (fun i => u i t) l (𝓝 (g t)))
    (hd : TendstoUniformlyOn u' v l (Icc a b)) :
    TendstoUniformlyOn u g l (Icc a b) := by
  have huni := tendstoUniformlyOn_primitive hab (g a) hv hu (hg a ⟨le_rfl, hab⟩) hd
  exact huni.congr_right (fun s hs => (tendsto_nhds_unique (hg s hs) (huni.tendsto_at hs)).symm)

theorem limit_eq_initial_add_integral [NeBot l] (hab : a ≤ b)
    {u u' : ι → ℝ → E} {v g : ℝ → E}
    (hv : ContinuousOn v (Icc a b))
    (hu : ∀ᶠ i in l, ∀ t ∈ Icc a b, HasDerivWithinAt (u i) (u' i t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, Tendsto (fun i => u i t) l (𝓝 (g t)))
    (hd : TendstoUniformlyOn u' v l (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    g t = g a + ∫ s in a..t, v s := by
  have huni := tendstoUniformlyOn_primitive hab (g a) hv hu (hg a ⟨le_rfl, hab⟩) hd
  exact (tendsto_nhds_unique (hg t ht) (huni.tendsto_at ht)).trans
    (primitive_eq_integral hab (g a) v ht)

end FlowAnalysis.ClosedIntervalDerivativeLimit
