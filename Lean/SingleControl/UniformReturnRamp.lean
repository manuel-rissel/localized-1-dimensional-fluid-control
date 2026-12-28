module
public import SingleControl.UniformReturnCommands

/-! A scalar unit step with a common compactly supported differential. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set Filter
open scoped ContDiff Topology

variable {a b : ℝ} {g : ℝ → ℝ} {ι : Type}

structure Ramp (a b : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  start : g a = 0
  stop : g b = 1
  bound : ∀ t, |g t| ≤ 1
  support : ∃ s t, a < s ∧ s < t ∧ t < b ∧ tsupport (deriv g) ⊆ Icc s t

theorem ramp (hab : a < b) : ∃ g : ℝ → ℝ, Ramp a b g := by
  obtain ⟨s,hs,hb⟩ := exists_between hab
  obtain ⟨t,hst,ht⟩ := exists_between hb
  let g := fun r => Real.smoothTransition ((r-s)/(t-s))
  have hd := sub_pos.mpr hst
  have hz (r : ℝ) (hr : r < s) : g r = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hr.le) hd.le)
  have ho (r : ℝ) (hr : t < r) : g r = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  refine ⟨g,hg,hz _ hs,ho _ ht,fun _ =>
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _),
    s,t,hs,hst,ht,?_⟩
  apply closure_minimal _ isClosed_Icc
  intro r hr
  constructor
  · by_contra! h
    have he : g =ᶠ[𝓝 r] (fun _ => 0) := (gt_mem_nhds h).mono hz
    apply hr
    simp [he.deriv_eq]
  · by_contra! h
    have he : g =ᶠ[𝓝 r] (fun _ => 1) := (lt_mem_nhds h).mono ho
    apply hr
    simp [he.deriv_eq]

def stroke (d : ι → ℝ) (g : ℝ → ℝ) (α : ℝ) (i : ι) := (α * d i) • deriv g

theorem Ramp.commands (hg : Ramp a b g) (d : ι → ℝ) : Commands a b (stroke d g) := by
  obtain ⟨s,t,hs,hst,ht,hsub⟩ := hg.support
  have h : ContDiff ℝ ∞ (deriv g) := ContDiff.deriv' (by simpa using hg.smooth)
  refine ⟨s,t,hs,hst,ht,fun α i => contDiff_const.smul h,
    fun α i => (tsupport_smul_subset_right (fun _ => α * d i) (deriv g)).trans hsub,?_⟩
  intro i n
  simp only [stroke,iteratedDeriv_const_smul_field]
  exact (continuous_fst.mul continuous_const).smul
    ((h.continuous_iteratedDeriv n (by simp)).comp continuous_snd)

theorem Ramp.deriv (hg : Ramp a b g) (α s : ℝ) :
    HasDerivAt (fun t => α * g (a+t)) (α * _root_.deriv g (a+s)) s := by
  have hp := ((hg.smooth.differentiable (by simp) (a+s)).hasDerivAt).comp s
    ((hasDerivAt_id' s).const_add a)
  simpa only [Function.comp_def,mul_one] using hp.const_mul α

end SingleControl.UniformReturn
