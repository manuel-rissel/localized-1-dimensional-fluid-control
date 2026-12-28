module
public import Boundary.TubeProfile
import PDE.Analysis.MeasureTheory.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Time derivative of a moving tube

At each spatial point the exponential profile is absolutely continuous
in time. To integrate this identity in L², pair it with an arbitrary
L² function and apply Fubini to the explicit speed. This avoids evaluating
a Bochner integral at a point of the spatial domain.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω : Set Plane} {κ η M S : ℝ} {z v : ℝ → Vec} {r d : ℝ → ℝ}
local notation "σ" => volume.restrict Ω

private theorem tube_ac (hz : AbsolutelyContinuousOnInterval z 0 S)
    (hr : AbsolutelyContinuousOnInterval r 0 S) (x : Plane) :
    AbsolutelyContinuousOnInterval (fun s => tubeCap κ η M (z s) (r s) x) 0 S := by
  let y := fun s => ‖vector x - z s‖
  have hy : AbsolutelyContinuousOnInterval y 0 S :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
      ((ContDiffOn.absolutelyContinuousOnInterval (f := fun _ => vector x) contDiffOn_const).sub hz)
  let f := fun s => y s ^ 2 - (r s)^2
  have hf : AbsolutelyContinuousOnInterval f 0 S := by
    unfold f
    simp only [sq]
    exact (hy.mul hy).sub (hr.mul hr)
  let g := fun q : ℝ => η + M * Real.exp (q / κ)
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  obtain ⟨C,hC⟩ := hf.exists_bound
  obtain ⟨K,hK⟩ := hg.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (-C) C) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun s hs => abs_le.mp (hC s hs)) hf

private theorem tube_dt {s : ℝ} (hv : HasDerivAt z (v s) s) (hd : HasDerivAt r (d s) s)
    (x : Plane) : HasDerivAt (fun t => tubeCap κ η M (z t) (r t) x)
      (tubeSpeed κ M (z s) (v s) (r s) (d s) x) s := by
  have h := ((hv.const_sub (vector x)).norm_sq.sub (hd.pow 2)).div_const κ
  apply ((h.exp.const_mul M).const_add η).congr_deriv
  simp only [tubeSpeed,tubeExp,inner_neg_right,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    Pi.sub_apply,Pi.pow_apply]
  ring

private theorem integral_scalar {μ : Measure ℝ} [IsFiniteMeasure μ]
    {A : ℝ → Scalar Ω} {F : ℝ → Plane → ℝ} {u : Scalar Ω} (hm : MemLp A 2 μ)
    (hf : AEStronglyMeasurable (Function.uncurry F) (μ.prod σ))
    (ha : ∀ᵐ s ∂μ, ∀ᵐ x ∂σ, A s x = F s x)
    (hu : ∀ᵐ x ∂σ, u x = ∫ s, F s x ∂μ) :
    u = ∫ s, A s ∂μ := by
  have he : MemLp (Function.uncurry F) 2 (μ.prod σ) := by
    apply (memLp_two_iff_integrable_sq hf).mpr
    apply (integrable_prod_iff (hf.pow 2)).mpr
    constructor
    · filter_upwards [ha] with s hs
      exact (Lp.memLp (A s)).integrable_sq.congr
        (hs.mono (fun x hx => congrArg (· ^ 2) hx))
    · refine (hm.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).congr ?_
      filter_upwards [ha] with s hs
      rw [Lp.norm_sq_eq_integral_sq]
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      change _ = ‖(F s x)^2‖
      rw [hx,Real.norm_of_nonneg (sq_nonneg _)]
  apply ext_inner_left ℝ
  intro p
  have hi : Integrable (Function.uncurry fun s x => p x * F s x) (μ.prod σ) :=
    ((Lp.memLp p).comp_snd μ).integrable_mul he
  rw [← integral_inner (hm.integrable (by norm_num)),L2.inner_def]
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [Real.inner_apply,hx,integral_const_mul]
  · apply integral_congr_ae
    filter_upwards [ha] with s hs
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [Real.inner_apply,hx]

theorem tube_time (hS : 0 ≤ S) (hz : AbsolutelyContinuousOnInterval z 0 S)
    (hr : AbsolutelyContinuousOnInterval r 0 S)
    (hv : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), HasDerivAt z (v t) t)
    (hd : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), HasDerivAt r (d t) t)
    {Q A : ℝ → Scalar Ω}
    (hQ : ∀ t ∈ Icc 0 S, ∀ᵐ x ∂σ, Q t x = tubeCap κ η M (z t) (r t) x)
    (hA : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ᵐ x ∂σ,
      A t x = tubeSpeed κ M (z t) (v t) (r t) (d t) x)
    (hm : MemLp A 2 (volume.restrict (Icc 0 S))) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Q t - Q 0 = ∫ s in (0:ℝ)..t, A s := by
  let F := fun s => tubeSpeed κ M (z s) (v s) (r s) (d s)
  let μ := volume.restrict (Ioc (0:ℝ) t)
  have hs : Ioc 0 t ⊆ Icc 0 S := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hv' := ae_restrict_of_ae_restrict_of_subset hs hv
  have hd' := ae_restrict_of_ae_restrict_of_subset hs hd
  have hi : uIcc 0 t ⊆ uIcc 0 S := by
    rw [uIcc_of_le ht.1,uIcc_of_le hS]
    exact Icc_subset_Icc_right ht.2
  rw [intervalIntegral.integral_of_le ht.1]
  refine integral_scalar (F := F) (hm.mono_measure (Measure.restrict_mono_set _ hs)) ?_
    (ae_restrict_of_ae_restrict_of_subset hs hA) ?_
  · have hsub : Ioc 0 t ⊆ uIcc 0 S := by rwa [uIcc_of_le hS]
    have hz' : AEStronglyMeasurable z μ :=
      (hz.continuousOn.mono hsub).aestronglyMeasurable measurableSet_Ioc
    have hr' : AEStronglyMeasurable r μ :=
      (hr.continuousOn.mono hsub).aestronglyMeasurable measurableSet_Ioc
    have hvm : AEStronglyMeasurable v μ :=
      (stronglyMeasurable_deriv z).aestronglyMeasurable.congr (hv'.mono (fun _ h => h.deriv))
    have hdm : AEStronglyMeasurable d μ :=
      (stronglyMeasurable_deriv r).aestronglyMeasurable.congr (hd'.mono (fun _ h => h.deriv))
    have hx : AEStronglyMeasurable (fun p : ℝ × Plane => vector p.2) (μ.prod σ) :=
      (vectorEquiv.continuous.comp continuous_snd).aestronglyMeasurable
    have hy := hx.sub hz'.comp_fst
    have hK : AEStronglyMeasurable (fun _ : ℝ × Plane => κ) (μ.prod σ) := aestronglyMeasurable_const
    have hE := Real.continuous_exp.comp_aestronglyMeasurable
      (((hy.norm.pow 2).sub (hr'.comp_fst.pow 2)).div₀ hK)
    have hI := hy.inner (𝕜 := ℝ) hvm.comp_fst
    exact (hE.const_mul M).mul (((hI.const_mul (-2)).sub
      ((hr'.comp_fst.const_mul 2).mul hdm.comp_fst)).div₀ hK)
  · filter_upwards [Lp.coeFn_sub (Q t) (Q 0),hQ t ht,hQ 0 (left_mem_Icc.mpr hS)]
      with x hx hxt hx0
    have he := ((tube_ac (κ := κ) (η := η) (M := M) hz hr x).mono hi).integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le ht.1] at he
    rw [hx,Pi.sub_apply,hxt,hx0,← he]
    apply integral_congr_ae
    filter_upwards [hv',hd'] with s hvₛ hdₛ
    exact (tube_dt hvₛ hdₛ x).deriv

end LocalizedBoundary
