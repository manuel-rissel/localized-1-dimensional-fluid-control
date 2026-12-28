module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SobolevNorm
public import FlowAnalysis.RoughEnergySpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Genuine Bochner representatives and estimates on moving intervals

The integrability predicate in the statement is expressed entirely in
terms of the L² classes and the weighted Fourier integrals. We identify it
with Bochner L² membership in the actual Sobolev space. Integrals on short
intervals are small uniformly in the position of the interval. The last
identity records the precise Jacobian in the fast time variable.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.ForceBochner

open Set MeasureTheory FlowAnalysis Registry PeriodRealSobolev

attribute [local irreducible] TorusSobolev.HasOrder

variable {r : ℕ} {T : ℝ} {f : ℝ → L2}

theorem norm_eq (r : ℕ) (v : Space period_pos (r : ℝ)) :
    hsNorm r v.val = period * ‖v‖ := by
  rw [SobolevNorm.hsNorm_eq,volumeNorm]
  exact congrArg (period * ·) (physicalNorm_two_pi (r : ℝ) (Nat.cast_nonneg r) v)

/-- Lusin–Souslin applied to the continuous injective inclusion. The
Sobolev space has its own norm topology, which is stronger than L². -/
theorem measurable_lift {μ : Measure ℝ} (v : ℝ → Space period_pos (r : ℝ))
    (hv : AEStronglyMeasurable (fun t => (v t).val) μ) : AEStronglyMeasurable v μ := by
  let V := Space period_pos (r : ℝ)
  let : SecondCountableTopology (TorusSobolev.Sobolev (r : ℝ)) :=
    RoughEnergySpace.sobolev_secondCountable _
  let : SecondCountableTopology V :=
    (coordinateIsometry period_pos (r : ℝ)).isometry.isEmbedding.secondCountableTopology
  let : CompleteSpace V := completeSpace_of_nonneg period_pos (Nat.cast_nonneg r)
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace L2 := borel L2
  let : BorelSpace L2 := ⟨rfl⟩
  let I : V →L[ℂ] L2 := inclusion period_pos (r : ℝ) (Nat.cast_nonneg r)
  have hinj : Function.Injective I := fun _ _ h => Subtype.ext h
  have he := I.continuous.measurableEmbedding hinj
  change AEStronglyMeasurable (I ∘ v) μ at hv
  have hm : AEMeasurable (I ∘ v) μ := hv.aemeasurable
  exact (he.aemeasurable_comp_iff.mp hm).aestronglyMeasurable

/-- The Bochner representative coincides almost everywhere with the
specified L² classes. Values at an exceptional set are immaterial. -/
theorem memL2Hs_iff : MemL2Hs r T f ↔
    ∃ v : ℝ → Space period_pos (r : ℝ), MemLp v 2 (volume.restrict (Icc 0 T)) ∧
      (fun t => (v t).val) =ᵐ[volume.restrict (Icc 0 T)] f := by
  classical
  constructor
  · rintro ⟨hf,hr,hi⟩
    let v : ℝ → Space period_pos (r : ℝ) :=
      fun t => if h : MemHs r (f t) then ⟨f t,(SobolevNorm.memHs_iff_subspace _ _).mp h⟩ else 0
    have he : (fun t => (v t).val) =ᵐ[volume.restrict (Icc 0 T)] f := by
      filter_upwards [hr] with t ht
      have hv : v t = (⟨f t,(SobolevNorm.memHs_iff_subspace _ _).mp ht⟩ :
          Space period_pos (r : ℝ)) := by
        unfold v
        erw [dite_eq_left ht]
      exact congrArg (fun z : Space period_pos (r : ℝ) => z.val) hv
    refine ⟨v,(memLp_two_iff_integrable_sq_norm (measurable_lift v (hf.congr he.symm))).mpr ?_,he⟩
    apply (hi.div_const (period ^ 2)).congr
    filter_upwards [he] with t ht
    rw [← ht,norm_eq,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 period_pos.ne')]
  · rintro ⟨v,hv,he⟩
    refine ⟨((inclusion period_pos (r : ℝ) (Nat.cast_nonneg r)).continuous.comp_aestronglyMeasurable
      hv.aestronglyMeasurable).congr he,?_,?_⟩
    · filter_upwards [he] with t ht
      rw [← ht]
      exact SobolevNorm.memHs _ _
    · apply (((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul
        (period ^ 2)).congr
      filter_upwards [he] with t ht
      rw [← ht,norm_eq,mul_pow]

/-- Uniform absolute continuity for the moving intervals used in the
short-time estimates. No time continuity or essential supremum bound
on the prescribed force is needed. -/
theorem short_integral (hT : 0 ≤ T) (hf : MemL2Hs r T f) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ, 0 ≤ a → b ≤ T → a ≤ b → b-a < δ →
      (∫ t in a..b, hsNorm r (f t) ^ 2) < ε := by
  let E := fun t => hsNorm r (f t) ^ 2
  have hi : IntegrableOn E (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact hf.2.2
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hT] at hc
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ,hδ,?_⟩
  intro a b ha hb hab hd
  have h' := h b ⟨ha.trans hab,hb⟩ a ⟨ha,hab.trans hb⟩ (by
    rwa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)])
  have J (t : ℝ) (h₀ : 0 ≤ t) (ht : t ≤ T) : IntervalIntegrable E volume 0 t := by
    apply hi.intervalIntegrable.mono_set
    rw [uIcc_of_le h₀,uIcc_of_le hT]
    exact Icc_subset_Icc_right ht
  rw [Real.dist_eq,intervalIntegral.integral_interval_sub_left
    (J b (ha.trans hab) hb) (J a ha (hab.trans hb))] at h'
  exact (le_abs_self _).trans_lt h'

theorem scaled_integral (E : ℝ → ℝ) (a d : ℝ) :
    (∫ s in (0 : ℝ)..1, d ^ 2 * E (a + d * s)) =
      d * (∫ t in a..a+d, E t) := by
  have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) E d a
  rw [smul_eq_mul,mul_zero,add_zero,mul_one] at he
  rw [intervalIntegral.integral_const_mul, pow_two, mul_assoc, he]

/-- The squared norm integral of the fast-time force d f(a+d s)
is o(d) uniformly over all admissible starting times. -/
theorem scaled_small (hT : 0 ≤ T) (hf : MemL2Hs r T f) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a d : ℝ, 0 ≤ a → a+d ≤ T → 0 < d → d < δ →
      (∫ s in (0 : ℝ)..1, d ^ 2 * hsNorm r (f (a+d*s)) ^ 2) < d * ε := by
  obtain ⟨δ,hδ,h⟩ := short_integral hT hf ε hε
  refine ⟨δ,hδ,?_⟩
  intro a d ha hb hd hd'
  rw [scaled_integral (fun t => hsNorm r (f t) ^ 2) a d]
  exact mul_lt_mul_of_pos_left (h a (a+d) ha hb (le_add_of_nonneg_right hd.le)
    (by rwa [add_sub_cancel_left])) hd

end ControlFoundations.ForceBochner
