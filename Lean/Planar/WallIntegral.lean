module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Concentration
public import PDE.Analysis.MeasureTheory.LpNorm
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Quadratic integral of tangential traces

The map in the constrained trace argument is evaluated on the actual L² space of the
wall. The norm estimate uses the same Hölder argument as
Boundary.StressLimit. The wall may be parameterized in any coordinates
provided its measure is finite and positive on nonempty open subsets.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory Filter
open scoped Topology

variable {S Y : Type*} [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {μ : Measure S} [IsFiniteMeasure μ]

def wallQ (b : C(S,Y)) (h : Lp ℝ 2 μ) : Y := ∫ x, (h x)^2 • b x ∂μ

omit [TopologicalSpace S] [CompactSpace S] [BorelSpace S] [IsFiniteMeasure μ] in
private theorem norm_sq_int (f : Lp ℝ 2 μ) :
    Integrable (fun x => ‖f x‖^2) μ :=
  (Lp.memLp f).integrable_norm_pow (by norm_num)

omit [TopologicalSpace S] [CompactSpace S] [BorelSpace S] [IsFiniteMeasure μ] in
private theorem cauchy_wall (f g : Lp ℝ 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := fun x => ‖f x‖) (g := fun x => ‖g x‖)
    Real.HolderConjugate.two_two (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp f).norm)
    (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp g).norm)
  have he : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      √(∫ x, ‖f x‖^2 ∂μ) * √(∫ x, ‖g x‖^2 ∂μ) := by
    simpa [Real.rpow_two,one_div,Real.sqrt_eq_rpow] using ht
  rwa [← Lp.norm_sq_eq_integral_norm_sq,← Lp.norm_sq_eq_integral_norm_sq,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at he

omit [CompleteSpace Y] in
theorem wall_integrable (b : C(S,Y)) (g : Lp ℝ 2 μ) :
    Integrable (fun x => (g x)^2 • b x) μ := by
  have hi : Integrable (fun x => (g x)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using norm_sq_int g
  have hb := b.continuous.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  refine ((norm_sq_int g).mul_const ‖b‖).mono'
    (hi.aestronglyMeasurable.smul hb.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left (b.norm_coe_le_norm x) (sq_nonneg _)

omit [CompleteSpace Y] in
theorem wallQ_estimate (b : C(S,Y)) (f g : Lp ℝ 2 μ) :
    ‖wallQ b f - wallQ b g‖ ≤ ‖f+g‖ * ‖f-g‖ * ‖b‖ := by
  unfold wallQ
  rw [← integral_sub (wall_integrable b f) (wall_integrable b g)]
  have hi := ((Lp.memLp (f+g)).norm.integrable_mul (Lp.memLp (f-g)).norm).mul_const ‖b‖
  apply le_trans (norm_integral_le_of_norm_le hi ?_)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (cauchy_wall _ _) (norm_nonneg _)
  · filter_upwards [Lp.coeFn_add f g,Lp.coeFn_sub f g] with x hx hy
    rw [← sub_smul,sq_sub_sq,norm_smul,norm_mul,Pi.mul_apply,hx,hy,Pi.add_apply,Pi.sub_apply]
    exact mul_le_mul_of_nonneg_left (b.norm_coe_le_norm x) (by positivity)

omit [CompleteSpace Y] in
theorem wallQ_continuous (b : C(S,Y)) :
    Continuous (wallQ (μ := μ) b) := by
  rw [continuous_iff_continuousAt]
  intro g
  have ht : Continuous (fun f : Lp ℝ 2 μ => ‖f+g‖ * ‖f-g‖ * ‖b‖) := by fun_prop
  have h := ht.tendsto g
  simp only [sub_self,norm_zero,mul_zero,zero_mul] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun f => wallQ_estimate b f g) h)

theorem wallQ_near (b : C(S,Y)) (x : S) {δ : ℝ} (_hδ : 0 < δ)
    (f : Lp ℝ 2 μ) (hf : ‖f‖ = 1)
    (hs : ∀ᵐ y ∂μ, y ∉ {z | ‖b x - b z‖ < δ} → f y = 0) :
    ‖b x - wallQ b f‖ ≤ δ := by
  have hi : Integrable (fun y => (f y)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using norm_sq_int f
  have he : (∫ y, (f y)^2 ∂μ) = 1 := by
    have h := Lp.norm_sq_eq_integral_norm_sq f
    simpa only [hf,one_pow,Real.norm_eq_abs,sq_abs] using h.symm
  have hbx : (∫ y, (f y)^2 • b x ∂μ) = b x := by rw [integral_smul_const,he,one_smul]
  unfold wallQ
  conv_lhs => arg 1; lhs; rw [← hbx]
  rw [← integral_sub (hi.smul_const _) (wall_integrable b f)]
  apply le_trans (norm_integral_le_of_norm_le (hi.mul_const δ) ?_)
  · rw [integral_mul_const,he,one_mul]
  · filter_upwards [hs] with y hy
    by_cases h : ‖b x - b y‖ < δ
    · rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left h.le (sq_nonneg _)
    · simp [hy h]

variable [μ.IsOpenPosMeasure]

/-- The zero integral of each normal component and separation by the
wall values imply strict positivity in every unit dual direction. -/
theorem wall_detects (b : C(S,Y)) (h0 : (∫ x, b x ∂μ) = 0)
    (hspan : Submodule.span ℝ (range b) = ⊤)
    (L : Y →L[ℝ] ℝ) (hL : ‖L‖ = 1) : ∃ z ∈ range b, 0 < L z := by
  have hn : ∃ x, L (b x) ≠ 0 := by
    by_contra! hz
    have hs : Submodule.span ℝ (range b) ≤ LinearMap.ker L.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,rfl⟩
      exact hz x
    rw [hspan] at hs
    have he : L = 0 := by
      ext x
      exact hs (Submodule.mem_top)
    simp [he] at hL
  obtain ⟨x,hx⟩ := hn
  by_contra! hneg
  have hf : Continuous (fun x => -L (b x)) := (L.continuous.comp b.continuous).neg
  have hi := b.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hp := integral_pos_of_integrable_nonneg_nonzero hf (L.integrable_comp hi).neg
    (fun y => neg_nonneg.mpr (hneg _ ⟨y,rfl⟩)) (neg_ne_zero.mpr hx)
  rw [integral_neg,L.integral_comp_comm hi,h0,map_zero,neg_zero] at hp
  exact lt_irrefl _ hp

end Planar.Interior
