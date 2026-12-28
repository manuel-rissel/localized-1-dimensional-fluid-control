module
public import SingleControl.DataMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # L² control of the affine feedback with all parameters varying -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {ν K T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {P : Type} [TopologicalSpace P]
    (d : Feedback Ω P) (hT : 0 < T)

def corr (p : P) (u : C(Icc (0:ℝ) T,Scalar Ω)) : C(Icc (0:ℝ) T,H Ω) :=
  ⟨fun t => d.correction hT p u t,
    (d.continuous_correction hT u).comp (continuous_const.prodMk continuous_subtype_val)⟩

theorem corr_continuous (u : C(Icc (0:ℝ) T,Scalar Ω)) :
    Continuous fun p => corr d hT p u := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (d.continuous_correction hT u).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem feedback_cost {p q : P} (u : C(Icc (0:ℝ) T,Scalar Ω)) (F G : Lp (H Ω) 2 τ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in Ioc 0 t, ‖d.input hT F p u s - d.input hT G q u s‖^2) ≤
      2 * ‖F-G‖^2 + 2 * T * dist (corr d hT p u) (corr d hT q u)^2 := by
  let J := dist (corr d hT p u) (corr d hT q u)
  have hs : Ioc (0:ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hi : IntegrableOn (fun s => ‖(F-G) s‖^2) (Icc 0 T) := (Lp.memLp (F-G)).integrable_norm_pow (by norm_num)
  have hf := (d.input_mem hT _ (Lp.memLp F) p u).sub (d.input_mem hT _ (Lp.memLp G) q u)
  calc
    _ ≤ ∫ s in Ioc 0 t, (2 * ‖(F-G) s‖^2 + 2 * J^2) := by
      refine integral_mono_ae
        ((hf.mono_measure (Measure.restrict_mono_set _ hs)).integrable_norm_pow (by norm_num))
        (((hi.mono_set hs).const_mul 2).add (integrable_const _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset hs (Lp.coeFn_sub F G)] with s h h'
      have he := ContinuousMap.dist_apply_le_dist (⟨s,hs h⟩ : Icc (0:ℝ) T)
        (f := corr d hT p u) (g := corr d hT q u)
      rw [dist_eq_norm] at he
      rw [h',Pi.sub_apply,Feedback.input,Feedback.input,add_sub_add_comm]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      refine le_trans (pow_le_pow_left₀ (by positivity)
        (add_le_add (le_refl ‖F s - G s‖) he) 2) ?_
      nlinarith only [sq_nonneg (‖F s - G s‖ - J)]
    _ ≤ _ := by
      rw [integral_add ((hi.mono_set hs).const_mul 2) (integrable_const _),integral_const_mul,
        setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht.1,smul_eq_mul,
        Lp.norm_sq_eq_integral_norm_sq]
      refine add_le_add (mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hi (.of_forall fun s => sq_nonneg _) (.of_forall hs)) (by norm_num)) ?_
      change t * (2 * J^2) ≤ 2 * T * J^2
      nlinarith only [mul_le_mul_of_nonneg_right ht.2 (sq_nonneg J)]

end SingleControl.Reversal
