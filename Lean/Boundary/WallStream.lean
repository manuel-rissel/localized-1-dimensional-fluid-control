module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Conjugate

/-!
# Boundary values of the stream for a general flux

The arctangent tends to either half of π with sign determined by the
order of the source and the observation point. Zero total flux cancels
the constant part. The limit holds for every approach from the interior.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Spatial Filter Real
open scoped Topology

namespace HalfPlane

/-- The stream normalized to vanish on the complementary arc. -/
def wallStream (q s : ℝ → ℝ) (z : Plane) :=
  -(∫ y, q y * arctan ((z.1 - s y) / z.2)) / π

theorem wallStream_flux (s : ℝ → ℝ) : wallStream flux s = angleStream s := rfl

variable {q s : ℝ → ℝ}

omit spatialPair in
theorem limit_at_cut (hq : Integrable q) (hm : (∫ y, q y) = 0)
    (hs : Continuous s) {a : ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (hcut : ∀ᵐ y : ℝ, q y ≠ 0 → (y ∈ A ∧ s y < a) ∨ (y ∉ A ∧ a < s y)) :
    Tendsto (wallStream q s) (𝓝[upper] (a,0)) (𝓝 (-(∫ y in A, q y))) := by
  let f (z : Plane) (y : ℝ) := q y * arctan ((z.1 - s y)/z.2)
  let g (y : ℝ) := π * A.indicator q y - q y * (π/2)
  have hx : Tendsto Prod.fst (𝓝[upper] ((a,0) : Plane)) (𝓝 a) :=
    continuous_fst.continuousAt.continuousWithinAt
  have hy : Tendsto Prod.snd (𝓝[upper] ((a,0) : Plane)) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_snd.continuousAt.continuousWithinAt,self_mem_nhdsWithin⟩
  have hi := tendsto_inv_nhdsGT_zero.comp hy
  have ht : ∀ᵐ y : ℝ, Tendsto (fun z => f z y) (𝓝[upper] (a,0)) (𝓝 (g y)) := by
    filter_upwards [hcut] with y h
    by_cases he : q y = 0
    · simpa [f,g,indicator,he] using (tendsto_const_nhds (x := (0:ℝ)) (f := 𝓝[upper] (a,0)))
    rcases h he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have hl := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
        ((hx.sub_const (s y)).pos_mul_atTop (sub_pos.mpr h₂) hi)
      rw [show g y = q y * (π/2) by simp [g,h₁]; ring]
      simpa only [Function.comp_def,f,div_eq_mul_inv] using hl.const_mul (q y)
    have hl := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp
      ((hx.sub_const (s y)).neg_mul_atTop (sub_neg.mpr h₂) hi)
    rw [show g y = q y * -(π/2) by simp [g,h₁]]
    simpa only [Function.comp_def,f,div_eq_mul_inv] using hl.const_mul (q y)
  have hbound (z : Plane) (y : ℝ) : ‖f z y‖ ≤ |q y| * (π/2) := by
    unfold f
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩) (abs_nonneg _)
  have hmeas (z : Plane) : AEStronglyMeasurable (f z) volume :=
    hq.aestronglyMeasurable.mul
      (continuous_arctan.comp ((continuous_const.sub hs).div_const z.2)).aestronglyMeasurable
  have hl := tendsto_integral_filter_of_dominated_convergence (F := f) _
    (Eventually.of_forall hmeas) (Eventually.of_forall (fun z => Eventually.of_forall (hbound z)))
    (hq.abs.mul_const _) ht
  have hg : (∫ y, g y) = π * ∫ y in A, q y := by
    unfold g
    rw [integral_sub ((hq.indicator hA).const_mul _) (hq.mul_const _),integral_const_mul,
      integral_indicator hA,integral_mul_const,hm,zero_mul,sub_zero]
  rw [hg] at hl
  have e := hl.neg.div_const π
  rw [neg_div,mul_div_cancel_left₀ _ pi_pos.ne'] at e
  exact e

omit spatialPair in
/-- The trace is the negative primitive of the prescribed density. -/
theorem wallStream_limit (hq : Continuous q) (hl : Function.support q ⊆ Icc (1:ℝ) 4)
    (hm : (∫ y, q y) = 0) (hs : Continuous s) (ho : StrictMonoOn s (Icc 0 5))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 5) :
    Tendsto (wallStream q s) (𝓝[upper] (s t,0)) (𝓝 (-(∫ y in (0:ℝ)..t, q y))) := by
  rw [intervalIntegral.integral_of_le ht.1.le]
  have hi : Integrable q := hq.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hl)
  apply limit_at_cut hi hm hs measurableSet_Ioc
  filter_upwards [show ∀ᵐ y : ℝ, y ≠ t from ae_iff.mpr (by simp)] with y hy hn
  have hb := hl hn
  have hy' : y ∈ Icc (0:ℝ) 5 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  rcases hy.lt_or_gt with h|h
  · exact Or.inl ⟨⟨by linarith [hb.1],h.le⟩,ho hy' (Ioo_subset_Icc_self ht) h⟩
  exact Or.inr ⟨fun hh => h.not_ge hh.2,ho (Ioo_subset_Icc_self ht) hy' h⟩

omit spatialPair in
theorem wallStream_limit_outside (hq : Continuous q) (hl : Function.support q ⊆ Icc (1:ℝ) 4)
    (hm : (∫ y, q y) = 0) (hs : Continuous s) (ho : StrictMonoOn s (Icc 0 5))
    {u : ℝ} (hu : u ≤ s 1 ∨ s 4 ≤ u) :
    Tendsto (wallStream q s) (𝓝[upper] (u,0)) (𝓝 0) := by
  have hi : Integrable q := hq.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hl)
  have hb : Function.support q ⊆ Icc (0:ℝ) 5 :=
    hl.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  rcases hu with h|h
  · have hcut := limit_at_cut hi hm hs (a := u) MeasurableSet.empty
    suffices ht : ∀ᵐ y : ℝ, q y ≠ 0 → u < s y by simpa using hcut (by simpa using ht)
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ 1 from ae_iff.mpr (by simp)] with y hy hn
    exact h.trans_lt (ho (by norm_num) (hb hn) ((hl hn).1.lt_of_ne hy.symm))
  have hcut := limit_at_cut hi hm hs (a := u) MeasurableSet.univ
  suffices ht : ∀ᵐ y : ℝ, q y ≠ 0 → s y < u by simpa [hm] using hcut (by simpa using ht)
  filter_upwards [show ∀ᵐ y : ℝ, y ≠ 4 from ae_iff.mpr (by simp)] with y hy hn
  exact (ho (hb hn) (by norm_num) ((hl hn).2.lt_of_ne hy)).trans_le h

omit spatialPair in
/-- Uniform control on the entire half-plane, including near infinity. -/
theorem wallStream_bound (hq : Integrable q) (z : Plane) :
    ‖wallStream q s z‖ ≤ (∫ y, |q y|) / 2 := by
  rw [wallStream,norm_div,norm_neg,Real.norm_eq_abs π,abs_of_pos pi_pos]
  apply (div_le_iff₀ pi_pos).mpr
  rw [show (∫ y, |q y|) / 2 * π = (∫ y, |q y|) * (π/2) by ring,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hq.abs.mul_const _)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩) (abs_nonneg _)

end HalfPlane

namespace WallExtension
open HalfPlane
variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {d : DiscMap Ω} (a : WallExtension d c)
  {q : ℝ → ℝ} {ψ : Plane → ℝ}

omit spatialPair in
theorem trace_at (hψ : Continuous ψ) (he : EqOn (ψ ∘ a.F) (wallStream q a.s) upper)
    {u r : ℝ} (h : Tendsto (wallStream q a.s) (𝓝[upper] (u,0)) (𝓝 r)) :
    ψ (a.F (u,0)) = r := by
  have hv : Tendsto (fun b : ℝ => (u,b)) (𝓝[>] 0) (𝓝[upper] (u,0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  have hc : Tendsto (ψ ∘ a.F) (𝓝[upper] (u,0)) (𝓝 (ψ (a.F (u,0)))) :=
    (hψ.comp a.regular.continuous).continuousAt.continuousWithinAt
  exact tendsto_nhds_unique ((hc.congr' (eventuallyEq_of_mem self_mem_nhdsWithin he)).comp hv)
    (h.comp hv)

omit spatialPair in
theorem stream_trace (hq : Continuous q) (hl : Function.support q ⊆ Icc (1:ℝ) 4)
    (hm : (∫ y, q y) = 0) (hψ : Continuous ψ)
    (he : EqOn (ψ ∘ a.F) (wallStream q a.s) upper) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 5) :
    ψ (c.ξ t) = -(∫ y in (0:ℝ)..t, q y) := by
  rw [← a.wall t ht]
  exact a.trace_at hψ he (wallStream_limit hq hl hm a.labels a.increasing ht)

omit spatialPair in
theorem stream_flux (hq : Continuous q) (hl : Function.support q ⊆ Icc (1:ℝ) 4)
    (hm : (∫ y, q y) = 0) (hψ : Differentiable ℝ ψ)
    (he : EqOn (ψ ∘ a.F) (wallStream q a.s) upper)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) :
    Transit.dot (c.n y 0,c.n y 1) (Extension.field ψ (c.ξ y)) = q y / c.rate y := by
  have hd : HasDerivAt (ψ ∘ c.ξ) (-q y) y :=
    (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 y)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt).neg.congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hy).mono (fun t h => a.stream_trace hq hl hm hψ.continuous he t h))
  have hξ := ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
    (by simp)).hasDerivAt
  have hh := ((hψ (c.ξ y)).hasFDerivAt.comp_hasDerivAt y hξ).unique hd
  have h₀ := congrArg (fun v : Vec => v 0) (ht y hy)
  have h₁ := congrArg (fun v : Vec => v 1) (ht y hy)
  simp [vector] at h₀ h₁
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates,h₀,h₁] at hh
  simp only [smul_eq_mul] at hh
  apply (eq_div_iff (c.rate_pos y).ne').mpr
  simp [Transit.dot,Extension.field]
  linarith

theorem first_flux (hψ : Differentiable ℝ ψ)
    (he : EqOn (ψ ∘ a.F) (wallStream (fun y => (GatePair.P₁ y).1) a.s) upper)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (y : ℝ) (hy : y ∈ Ioc (1:ℝ) 2) :
    Transit.dot (c.n y 0,c.n y 1) (Extension.field ψ (c.ξ y)) = -inlet c y := by
  have hl : Function.support (fun y => (GatePair.P₁ y).1) ⊆ Icc (1:ℝ) 4 :=
    fun _ h => GatePair.P₁_localized (subset_tsupport _ (fun e => h (congrArg Prod.fst e)))
  have hy' : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw [a.stream_flux GatePair.P₁_smooth.continuous.fst hl GatePair.P₁_flux hψ he ht y hy']
  have hg := GatePair.g_off y (by intro h; linarith [h.1,hy.2])
  simp [GatePair.P₁,hg,inlet,c.rate_inlet y ⟨hy.1.le,hy.2⟩,neg_div]

end WallExtension
end LocalizedBoundary
