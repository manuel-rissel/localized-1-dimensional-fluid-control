module
public import Boundary.Feedback

/-!
# Bounds for the affine force

Compactness bounds the linear part uniformly in the parameter and time.
For the difference of two inputs with the same parameter, the prescribed
force and the affine offset cancel before integration.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Feedback
open Spatial Set MeasureTheory Filter

variable {Ω : Set Plane} {P : Type*} [TopologicalSpace P] [CompactSpace P] {T : ℝ}
  (d : Feedback Ω P) (hT : 0 < T) (F : ℝ → H Ω)
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

private theorem linear_bound (T : ℝ) :
    ∃ L : ℝ, ∀ p : P, ∀ s ∈ Icc 0 T, ∀ z : Scalar Ω,
      ‖d.L p s z‖^2 ≤ L^2 * ‖z‖^2 := by
  obtain ⟨L,hL⟩ := (isCompact_univ.prod (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn
    d.cL.continuousOn
  refine ⟨L,fun p s hs z => ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((d.L p s).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (hL (p,s) ⟨mem_univ _,hs⟩) (norm_nonneg _))) 2

private theorem sum_sq (a b : H Ω) :
    ‖a + b‖^2 ≤ 2 * ‖a‖^2 + 2 * ‖b‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
  nlinarith only [sq_nonneg (‖a‖ - ‖b‖)]

theorem growth (hf : MemLp F 2 τ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ p u (t : Icc (0:ℝ) T),
        (∫ s in Ioc (0:ℝ) t.val, ‖d.input hT F p u s‖^2) ≤
          A + B * ∫ s in Ioc (0:ℝ) t.val, ‖u (projIcc 0 T hT.le s)‖^2 := by
  obtain ⟨L,hL⟩ := d.linear_bound T
  obtain ⟨b,hb⟩ := (isCompact_univ.prod (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn
    d.cb.continuousOn
  let f (s : ℝ) := 2 * ‖F s‖^2 + 4 * b^2
  have hi : IntegrableOn f (Icc 0 T) :=
    ((hf.integrable_norm_pow (by norm_num)).const_mul 2).add (integrable_const _)
  have h₀ (s : ℝ) : 0 ≤ f s := by unfold f; positivity
  refine ⟨∫ s in Icc 0 T, f s,4 * L^2,integral_nonneg h₀,by positivity,?_⟩
  intro p u t
  have sub : Ioc (0:ℝ) t.val ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.property.2)
  have hu : IntegrableOn (fun s => ‖u (projIcc 0 T hT.le s)‖^2) (Ioc 0 t.val) :=
    ((u.continuous.comp continuous_projIcc).norm.pow 2).integrableOn_Ioc
  have hj : IntegrableOn (fun s => ‖d.input hT F p u s‖^2) (Icc 0 T) :=
    (d.input_mem hT F hf p u).integrable_norm_pow (by norm_num)
  refine le_trans ?_ (add_le_add (setIntegral_mono_set hi (Eventually.of_forall h₀)
    (Eventually.of_forall sub)) le_rfl)
  rw [← integral_const_mul,← integral_add (hi.mono_set sub) (hu.const_mul (4 * L^2))]
  refine setIntegral_mono_on (hj.mono_set sub) ((hi.mono_set sub).add (hu.const_mul (4 * L^2)))
    measurableSet_Ioc ?_
  intro s hs
  let z := u (projIcc 0 T hT.le s)
  have hb' : ‖d.b p s‖^2 ≤ b^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hb (p,s) ⟨mem_univ _,sub hs⟩) 2
  change ‖F s + (d.b p s + d.L p s z)‖^2 ≤ 2 * ‖F s‖^2 + 4 * b^2 + 4 * L^2 * ‖z‖^2
  linarith only [sum_sq (F s) (d.b p s + d.L p s z), sum_sq (d.b p s) (d.L p s z),
    hb',hL p s (sub hs) z]

theorem bound (hf : MemLp F 2 τ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p (u : C(Icc (0:ℝ) T,Scalar Ω)), ‖u‖ ≤ R →
      (∫ s in Icc (0:ℝ) T, ‖d.input hT F p u s‖^2) ≤ M := by
  obtain ⟨A,B,hA,hB,h⟩ := d.growth hT F hf
  refine ⟨A + B * ∫ _ in Ioc (0:ℝ) T, R^2,
    add_nonneg hA (mul_nonneg hB (integral_nonneg fun _ => sq_nonneg _)),?_⟩
  intro p u hu
  rw [integral_Icc_eq_integral_Ioc]
  apply (h p u ⟨T,right_mem_Icc.mpr hT.le⟩).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hB
  apply setIntegral_mono ((u.continuous.comp continuous_projIcc).norm.pow 2).integrableOn_Ioc
    (integrable_const _)
  exact fun s => (sq_le_sq₀ (norm_nonneg _) hR).mpr ((u.norm_coe_le_norm _).trans hu)

theorem difference :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p u v (t : Icc (0:ℝ) T),
      (∫ s in Ioc (0:ℝ) t.val, ‖d.input hT F p u s - d.input hT F p v s‖^2) ≤
        C' * ∫ s in Ioc (0:ℝ) t.val, ‖u (projIcc 0 T hT.le s) - v (projIcc 0 T hT.le s)‖^2 := by
  obtain ⟨L,hL⟩ := d.linear_bound T
  refine ⟨L^2,sq_nonneg _,?_⟩
  intro p u v t
  let z (s : ℝ) := u (projIcc 0 T hT.le s) - v (projIcc 0 T hT.le s)
  have hz : Continuous z :=
    (u.continuous.comp continuous_projIcc).sub (v.continuous.comp continuous_projIcc)
  have hc : Continuous (fun s => d.L p s (z s)) :=
    (d.cL.comp (continuous_const.prodMk continuous_id)).clm_apply hz
  simp only [input,correction,add_sub_add_left_eq_sub,← map_sub]
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hc.norm.pow 2).integrableOn_Ioc
    ((hz.norm.pow 2).integrableOn_Ioc.const_mul _) measurableSet_Ioc ?_
  exact fun s hs => hL p s ⟨hs.1.le,hs.2.trans t.property.2⟩ (z s)

end LocalizedBoundary.Feedback
