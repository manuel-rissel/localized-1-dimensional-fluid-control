module
public import SingleControl.InjectRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Divergence integral of a field pointing outward on the wall -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


theorem outward_strict (dom : Domain Ω Γ) (hf : Depth Ω f)
    (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    (hn : ∀ x ∈ frontier Ω, 0 < ⟪V x,gradient f x⟫_ℝ) :
    0 ≤ ∫ x in Ω, divergence V x := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  apply le_of_tendsto (hf.rise_limit dom hv)
  filter_upwards [hf.outward_near dom hv hn,self_mem_nhdsWithin] with r hr hr'
  have hpos : 0 < r := hr'
  have hs := section_smooth rise_smooth hf.smooth r
  have he : wallIntegral Ω (sectionValue rise r f) V = ∫ x in Ω, divergence V x := by
    have h := wall_trace dom hs (contDiff_const (c := (1:ℝ))) hv hk
      (C := 1) (fun x hx => by simp [sectionValue,hf.zero x hx,rise])
    rw [wall_div Ω contDiff_const hv,show (fun _ : Plane => (1:ℝ)) = 1 from rfl,
      one_smul,one_mul] at h
    exact h
  rw [← he,wallIntegral]
  refine integral_mono_ae
    ((continuous_mem dom (hs.continuous.mul (divergence_smooth hv).continuous)).integrable
      (by norm_num))
    ((continuous_mem dom ((hv.continuous.inner (continuous_gradient hs)).add
      (hs.continuous.mul (divergence_smooth hv).continuous))).integrable (by norm_num))
    (ae_restrict_of_forall_mem dom.isOpen.measurableSet ?_)
  intro x hx
  apply le_add_of_nonneg_left
  rw [section_grad rise_smooth hf.smooth,real_inner_smul_right]
  rcases le_or_gt |f x| r with h|h
  · exact mul_nonneg (div_nonneg rise_mono.deriv_nonneg hpos.le) (hr x hx h)
  · rw [abs_of_neg (hf.interior x hx)] at h
    have he' : f x/r < -1 := (div_lt_iff₀ hpos).mpr (by linarith)
    simp [(rise_zero he').2]

theorem div_mix (dom : Domain Ω Γ) {W : Plane → Vec}
    (hv : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ W) (r : ℝ) :
    (∫ x in Ω, divergence (V+r • W) x) =
    (∫ x in Ω, divergence V x) + r*(∫ x in Ω, divergence W x) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hi := (continuous_mem dom (divergence_smooth hv).continuous).integrable (by norm_num)
  have hj := (continuous_mem dom (divergence_smooth hw).continuous).integrable (by norm_num)
  rw [← integral_const_mul,← integral_add hi (hj.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hd := hw.differentiable (by simp) x
  simp only [divergence,fderiv_add (hv.differentiable (by simp) x) (hd.const_smul r),
    fderiv_const_smul hd r,add_apply,smul_apply,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]

theorem outward (dom : Domain Ω Γ) (hf : Depth Ω f)
    (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    (hn : ∀ x ∈ frontier Ω, 0 ≤ ⟪V x,gradient f x⟫_ℝ) :
    0 ≤ ∫ x in Ω, divergence V x := by
  have ht' : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun r : ℝ => (∫ x in Ω, divergence V x) +
      r*(∫ x in Ω, divergence (gradient f) x)) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, divergence V x)) := by
    simpa using (tendsto_const_nhds (x := ∫ x in Ω, divergence V x)).add
      (ht'.mul_const
        (∫ x in Ω, divergence (gradient f) x))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← div_mix dom hv (smooth_gradient hf.smooth) r]
  apply outward_strict (V := V + r • gradient f) dom hf (hv.add (contDiff_const.smul (smooth_gradient hf.smooth)))
    (hk.add ((compact_gradient hf.compact).comp_left (g := fun v => r • v) (smul_zero _)))
  intro x hx
  simp only [Pi.add_apply,Pi.smul_apply,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hf.normal x hx,one_pow,mul_one]
  exact add_pos_of_nonneg_of_pos (hn x hx) hr

end SingleControl.Injection
