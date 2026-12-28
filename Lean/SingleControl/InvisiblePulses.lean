module
public import SingleControl.EndpointRankControl
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Zero-mean controls separating every positive heat mode -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter
open scoped Topology ContDiff

variable {ν T : ℝ}

open EndpointRank
variable {a : ℝ} {f : ℝ → ℝ}

def moment (ν T r : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ s, Real.exp (ν*r*(s-T)) * f s

def gain (ν T r : ℝ) (f : ℝ → ℝ) : ℝ := -moment ν T r (deriv f)

theorem moment_eq (hat : a < T) (hf : tsupport f ⊆ Ioo a T) (ν r : ℝ) :
    moment ν T r f = ∫ s in a..T, Real.exp (ν*r*(s-T)) * f s := by
  rw [intervalIntegral.integral_of_le hat.le]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => ?_)).symm
  rw [image_eq_zero_of_notMem_tsupport (f := f) (x := s)
    (fun hx => hs (Ioo_subset_Ioc_self (hf hx))),mul_zero]

theorem gain_by_parts (hat : a < T) (hc : ContDiff ℝ ∞ f) (hf : tsupport f ⊆ Ioo a T)
    (ν r : ℝ) : gain ν T r f = ν*r * moment ν T r f := by
  let w := fun s => Real.exp (ν*r*(s-T))
  have hw (s : ℝ) : HasDerivAt w (w s * (ν*r)) s := by
    simpa [w] using (((hasDerivAt_id' s).sub_const T).const_mul (ν*r)).exp
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun s => (hw s).continuousAt
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := T) hwc.continuousOn hc.continuous.continuousOn
    (fun s _ => hw s) (fun s _ => (hc.differentiable (by simp) s).hasDerivAt)
    ((hwc.mul continuous_const).intervalIntegrable _ _)
    ((hc.continuous_deriv (by simp)).intervalIntegrable _ _)
  have ha : f a = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (lt_irrefl a) (hf hx).1)
  have ht : f T = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (lt_irrefl T) (hf hx).2)
  unfold gain
  rw [moment_eq hat (tsupport_deriv_subset.trans hf),moment_eq hat hf,hb,ha,ht]
  simp only [mul_zero,sub_zero,zero_sub,neg_neg,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp [w]
  ring

theorem gain_shift (ν T r t : ℝ) (f : ℝ → ℝ) :
    gain ν T r (fun s => f (s+t)) = Real.exp (-ν*r*t) * gain ν T r f := by
  unfold gain moment
  rw [mul_neg, ← integral_add_right_eq_self (fun s => Real.exp (ν*r*(s-T)) * deriv f s) t,
    ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [deriv_comp_add_const,← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem integral_deriv_zero (hc : ContDiff ℝ ∞ f) (hf : tsupport f ⊆ Ioo a T) :
    (∫ s in a..T, deriv f s) = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub (fun s _ => hc.differentiable (by simp) s)
    ((hc.continuous_deriv (by simp)).intervalIntegrable _ _),
    image_eq_zero_of_notMem_tsupport (f := f) (x := a) (fun hx => (lt_irrefl a) (hf hx).1),
    image_eq_zero_of_notMem_tsupport (f := f) (x := T) (fun hx => (lt_irrefl T) (hf hx).2),
    sub_zero]

theorem pulses (hν : 0 < ν) (hat : a < T) :
    ∃ u : space a T true, (∀ r > 0, gain ν T r u.val ≠ 0) ∧
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∃ v : space a T true,
      ∀ r, gain ν T r v.val = Real.exp (-ν*r*t) * gain ν T r u.val := by
  obtain ⟨b,hb,hb'⟩ := exists_between hat
  obtain ⟨x,hx,hx'⟩ := exists_between hb'
  obtain ⟨f,hs,hk,hc,hf,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Ioo_mem_nhds hx hx')
  have ht := hs.trans (Ioo_subset_Ioo hb.le le_rfl)
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (by simpa using hc)
  have hd' := tsupport_deriv_subset.trans ht
  refine ⟨bundle (deriv f) hd hd' (fun _ => integral_deriv_zero hc ht),?_,
    b-a,sub_pos.mpr hb,fun t ht' => ?_⟩
  · intro r hr
    let w := fun s => Real.exp (ν*r*(s-T))
    have hw : Continuous w := by unfold w; fun_prop
    have hp : 0 < moment ν T r f :=
      integral_pos_of_integrable_nonneg_nonzero (f := w * f) (x := x)
        (hw.mul hc.continuous) ((hw.mul hc.continuous).integrable_of_hasCompactSupport hk.mul_left)
        (fun s => mul_nonneg (Real.exp_pos _).le (hf (mem_range_self s)).1)
        (by simp [w,h1])
    have he : moment ν T r (deriv f) = -(ν*r * moment ν T r f) := by
      rw [← gain_by_parts hat hc ht]
      simp [gain]
    change gain ν T r (deriv f) ≠ 0
    rw [gain_by_parts hat hd hd',he]
    exact mul_ne_zero (mul_pos hν hr).ne' (neg_ne_zero.mpr (mul_pos (mul_pos hν hr) hp).ne')
  · let g := fun s => f (s+t)
    have hg : ContDiff ℝ ∞ g := hc.comp (contDiff_id.add contDiff_const)
    have hg' : tsupport g ⊆ Ioo a T := by
      apply (tsupport_comp_subset_preimage f (continuous_id.add continuous_const)).trans
      intro s h
      obtain ⟨h₁,h₂⟩ : s + t ∈ Ioo b T := hs h
      exact ⟨by linarith [ht'.2],by linarith [ht'.1]⟩
    have hgd : ContDiff ℝ ∞ (deriv g) := ContDiff.deriv' (by simpa using hg)
    refine ⟨bundle (deriv g) hgd (tsupport_deriv_subset.trans hg')
      (fun _ => integral_deriv_zero hg hg'),fun r => ?_⟩
    change gain ν T r (deriv g) = Real.exp (-ν*r*t) * gain ν T r (deriv f)
    rw [show deriv g = fun s => deriv f (s+t) from funext (deriv_comp_add_const f t)]
    exact gain_shift _ _ _ _ _

end SingleControl.Invisible
