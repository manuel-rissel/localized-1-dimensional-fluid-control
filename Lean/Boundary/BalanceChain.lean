module

public import Boundary.Energy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The energy chain rule for a weak evolution

For a fixed time t test the increment with z(t). The nonnegative square
of the increment gives a one-sided estimate on the difference quotient
of the energy. Adding the primitive of the squared flux gives the common
integrable lower bound −‖G(t)‖². Truncation from above then permits
dominated convergence. Using both time directions gives equality.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.EnergyChain

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {a b : ℝ}

/-- The integral of translated slopes converges to the endpoint increment. -/
theorem slope_limit {q : ℝ → ℝ} (hq : Continuous q) (a b : ℝ) :
    Tendsto (fun h : ℝ => ∫ t in a..b, h⁻¹ * (q (t+h) - q t))
      (𝓝[≠] 0) (𝓝 (q b - q a)) := by
  have d (x : ℝ) := hasDerivAt_iff_tendsto_slope_zero.mp
    (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable x x)
      (hq.stronglyMeasurableAtFilter volume _) hq.continuousAt)
  refine ((d b).sub (d a)).congr ?_
  intro h
  simp only [smul_eq_mul, intervalIntegral.integral_same, sub_zero,
    intervalIntegral.integral_const_mul]
  have hq' : Continuous (fun t => q (t+h)) := hq.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_sub (hq'.intervalIntegrable a b)
    (hq.intervalIntegrable a b), intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hq.intervalIntegrable _ _)
      (hq.intervalIntegrable _ _) (hq.intervalIntegrable _ _), mul_sub]

/-- Integrate one-sided supporting slopes, assuming an integrable lower bound. -/
theorem integrate_support {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hl : l ≤ 𝓝[≠] 0) {q v w : ℝ → ℝ} (hab : a ≤ b) (hq : Continuous q)
    (hv : Integrable v (volume.restrict (Icc a b)))
    (hw : Integrable w (volume.restrict (Icc a b)))
    (hb : ∀ᶠ h in l, ∀ᵐ t ∂volume.restrict (Icc a b),
       -w t ≤ h⁻¹ * (q (t+h) - q t))
    (hs : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ p : ℝ → ℝ, HasDerivAt p (v t) t ∧
       ∀ᶠ h in l, h⁻¹ * (p (t+h) - p t) ≤ h⁻¹ * (q (t+h) - q t)) :
    (∫ t in a..b, v t) ≤ q b - q a := by
  let r (h t : ℝ) := h⁻¹ * (q (t+h) - q t)
  let f (h t : ℝ) := min (v t) (r h t)
  have hc (h : ℝ) : Continuous (r h) :=
    continuous_const.mul ((hq.comp (continuous_id.add continuous_const)).sub hq)
  have hm (h : ℝ) : AEStronglyMeasurable (f h) (volume.restrict (Icc a b)) :=
    (hv.aemeasurable.min (hc h).aemeasurable).aestronglyMeasurable
  have hi := hv.norm.add hw.norm
  have hd : ∀ᶠ h in l, ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖f h t‖ ≤ ‖v t‖ + ‖w t‖ := by
    filter_upwards [hb] with h hh
    filter_upwards [hh] with t ht
    change -w t ≤ r h t at ht
    simp only [f, Real.norm_eq_abs, abs_le, le_min_iff]
    constructor
    · constructor <;> linarith [neg_le_abs (v t), le_abs_self (w t), abs_nonneg (v t), abs_nonneg (w t)]
    · exact (min_le_left _ _).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have ht : ∀ᵐ t ∂volume.restrict (Icc a b), Tendsto (fun h => f h t) l (𝓝 (v t)) := by
    filter_upwards [hs] with t h
    obtain ⟨p, hp, he⟩ := h
    have hp' := (hasDerivAt_iff_tendsto_slope_zero.mp hp).mono_left hl
    simp only [smul_eq_mul] at hp'
    have hb' := (tendsto_const_nhds (x := v t)).min hp'
    rw [min_self] at hb'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hb' tendsto_const_nhds
      (he.mono (fun h hh => min_le_min_left _ hh))
      (Eventually.of_forall (fun _ => min_le_left _ _))
  have hf := tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖v t‖ + ‖w t‖) (Eventually.of_forall hm) hd hi ht
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab] at hf
  apply le_of_tendsto_of_tendsto hf ((slope_limit hq a b).mono_left hl)
  filter_upwards [hd] with h hh
  exact intervalIntegral.integral_mono hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hi.mono' (hm h) hh))
    ((hc h).intervalIntegrable _ _) (fun _ => min_le_right _ _)


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {A G : ℝ → V} {ε : ℝ}

/-- Supporting function obtained by freezing the test gradient. -/
def support (A : ℝ → V) (ε : ℝ) (g : V) (t : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..t, ‖A s‖^2) + ε * 2 * ⟪g, ∫ s in (0:ℝ)..t, A s⟫_ℝ

theorem support_increment (hA : MemLp A 2 volume) (ε : ℝ) (g : V) (t u : ℝ) :
    support A ε g u - support A ε g t =
      ∫ s in t..u, ‖A s‖^2 + ε * 2 * ⟪g, A s⟫_ℝ := by
  have hi (x y : ℝ) : IntervalIntegrable A volume x y :=
    ((hA.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hk (x y : ℝ) : IntervalIntegrable (fun s => ‖A s‖^2) volume x y :=
    ((memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA).intervalIntegrable
  have hg : IntervalIntegrable (fun s => ⟪g, A s⟫_ℝ) volume t u :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hi t u)).const_inner g)
  have hm : (∫ s in t..u, ⟪g, A s⟫_ℝ) = ⟪g, ∫ s in t..u, A s⟫_ℝ :=
    (innerSL ℝ g).intervalIntegral_comp_comm (hi t u)
  unfold support
  rw [intervalIntegral.integral_add (hk t u) (hg.const_mul _),
    intervalIntegral.integral_const_mul, hm, ← intervalIntegral.integral_interval_sub_left
      (hk 0 u) (hk 0 t), ← intervalIntegral.integral_interval_sub_left (hi 0 u) (hi 0 t),
      inner_sub_right]
  ring

theorem support_lower (hA : MemLp A 2 volume) (hε : ε = 1 ∨ ε = -1) (g : V)
    (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    -‖g‖^2 ≤ h⁻¹ * (support A ε g (t+h) - support A ε g t) := by
  let f (s : ℝ) := ‖A s‖^2 + ε * 2 * ⟪g, A s⟫_ℝ
  have hf (x y : ℝ) : IntervalIntegrable f volume x y := by
    have hi : IntervalIntegrable A volume x y :=
      ((hA.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hg : IntervalIntegrable (fun s => ⟪g, A s⟫_ℝ) volume x y :=
      intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hi).const_inner g)
    exact (((memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA).intervalIntegrable).add
      (hg.const_mul _)
  have hfg : (fun _ => -‖g‖^2) ≤ f := by
    intro s
    dsimp [f]
    have he := abs_le.mp (abs_real_inner_le_norm g (A s))
    rcases hε with rfl | rfl <;> nlinarith [sq_nonneg (‖A s‖ - ‖g‖)]
  rw [support_increment hA, ← div_eq_inv_mul]
  change -‖g‖^2 ≤ (∫ s in t..t+h, f s) / h
  rcases lt_or_gt_of_ne hh with hh | hh
  · have hi := intervalIntegral.integral_mono (show t+h ≤ t by linarith)
      intervalIntegrable_const (hf _ _) hfg
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    rw [le_div_iff_of_neg hh, intervalIntegral.integral_symm]
    linarith
  · have hi := intervalIntegral.integral_mono (show t ≤ t+h by linarith)
      intervalIntegrable_const (hf _ _) hfg
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    rw [le_div_iff₀ hh]
    linarith


variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {z : ℝ → U}

/-- Pair the weak time increment with a fixed admissible state. -/
def Paired (z : ℝ → U) (G A : ℝ → V) (t : ℝ) : Prop :=
  ∀ u : ℝ, ⟪z t, z u - z t⟫_ℝ =
    ⟪G t, (∫ s in (0:ℝ)..u, A s) - (∫ s in (0:ℝ)..t, A s)⟫_ℝ

omit [CompleteSpace V] in
theorem support_le {t h : ℝ} (hp : Paired z G A t) (hh : 0 < ε*h) :
    h⁻¹ * (support A ε (G t) (t+h) - support A ε (G t) t) ≤
    h⁻¹ * (((∫ s in (0:ℝ)..t+h, ‖A s‖^2) + ε * ‖z (t+h)‖^2) -
      ((∫ s in (0:ℝ)..t, ‖A s‖^2) + ε * ‖z t‖^2)) := by
  have hn : 0 ≤ h⁻¹ * ε := by
    rw [← div_eq_inv_mul, div_eq_mul_inv]
    rcases mul_pos_iff.mp hh with ⟨hε,hh⟩ | ⟨hε,hh⟩
    · exact (mul_pos hε (inv_pos.mpr hh)).le
    · exact (mul_pos_of_neg_of_neg hε (inv_lt_zero.mpr hh)).le
  have he := hp (t+h)
  rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq] at he
  have hx := sq_nonneg ‖z (t+h) - z t‖
  rw [norm_sub_sq_real, real_inner_comm] at hx
  unfold support
  linarith only [mul_nonneg hn hx, congrArg (fun r : ℝ => h⁻¹ * ε * r) he]

omit [CompleteSpace V] in
theorem integrable_pair (hA : MemLp A 2 volume)
    (hG : MemLp G 2 (volume.restrict (Icc a b))) :
    Integrable (fun s => ⟪G s, A s⟫_ℝ) (volume.restrict (Icc a b)) := by
  have hf := hA.restrict (Icc a b)
  refine (hG.norm.integrable_mul hf.norm).mono'
    (hG.aestronglyMeasurable.inner hf.aestronglyMeasurable) ?_
  filter_upwards with s
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm (G s) (A s)

theorem one_sided {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hl : l ≤ 𝓝[≠] 0) (hε : ε = 1 ∨ ε = -1) (hsign : ∀ᶠ h in l, 0 < ε*h)
    (hb : 0 ≤ b) (hz : Continuous z) (hA : MemLp A 2 volume)
    (hG : MemLp G 2 (volume.restrict (Icc 0 b)))
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 b), Paired z G A t) :
    ε * 2 * (∫ s in (0:ℝ)..b, ⟪G s, A s⟫_ℝ) ≤ ε * (‖z b‖^2 - ‖z 0‖^2) := by
  have hi : Integrable (fun s => ‖A s‖^2) :=
    (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA
  let q (t : ℝ) := (∫ s in (0:ℝ)..t, ‖A s‖^2) + ε * ‖z t‖^2
  have hq : Continuous q := (intervalIntegral.continuous_primitive
    (fun _ _ => hi.intervalIntegrable) 0).add (continuous_const.mul (hz.norm.pow 2))
  have hg := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have hv := (integrable_pair hA hG).const_mul (ε*2)
  have hs : (∫ t in (0:ℝ)..b, ‖A t‖^2 + ε*2*⟪G t,A t⟫_ℝ) ≤ q b - q 0 := by
    apply integrate_support hl hb hq (hi.integrableOn.add hv) hg
    · filter_upwards [hsign] with h hh
      filter_upwards [hp] with t ht
      have hn : h ≠ 0 := right_ne_zero_of_mul hh.ne'
      exact (support_lower hA hε (G t) t hn).trans (support_le ht hh)
    · filter_upwards [hp, ae_restrict_of_ae
        (LocallyIntegrable.ae_hasDerivAt_integral (hA.locallyIntegrable (by norm_num))),
        ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable)] with t ht hd hk
      refine ⟨support A ε (G t), ?_, hsign.mono (fun _ hh => support_le ht hh)⟩
      have hd' := (hasDerivAt_const t (G t)).inner ℝ (hd 0)
      simp only [inner_zero_left, add_zero] at hd'
      exact (hk 0).add (hd'.const_mul _)
  have hvi := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr hv
  unfold q at hs
  rw [intervalIntegral.integral_add hi.intervalIntegrable hvi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_same] at hs
  linarith

/-- Gelfand energy chain rule. No strong time derivative of z is needed. -/
theorem chain (hb : 0 ≤ b) (hz : Continuous z) (hA : MemLp A 2 volume)
    (hG : MemLp G 2 (volume.restrict (Icc 0 b)))
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 b), Paired z G A t) :
    ‖z b‖^2 - ‖z 0‖^2 = 2 * (∫ s in (0:ℝ)..b, ⟪G s, A s⟫_ℝ) := by
  have hd : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < 1*h := by simpa using
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin)
  have hu : ∀ᶠ h : ℝ in 𝓝[<] 0, 0 < (-1)*h := by simpa using
    (show ∀ᶠ h : ℝ in 𝓝[<] 0, h < 0 from self_mem_nhdsWithin)
  linarith only [one_sided (nhdsGT_le_nhdsNE 0) (.inl rfl) hd hb hz hA hG hp,
    one_sided (nhdsLT_le_nhdsNE 0) (.inr rfl) hu hb hz hA hG hp]

end LocalizedBoundary.EnergyChain
