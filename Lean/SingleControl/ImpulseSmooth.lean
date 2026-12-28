module
public import SingleControl.ImpulseDataLimit

/-! # Initial vorticity and smooth trace convergence for physical pulses -/
@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian
open SingleControl.Calibration (Wall)
open SingleControl.AppendixWall (Correction)
open scoped Topology ContDiff
variable {Ω Γ : Set Plane} {T J : ℝ}

theorem initial (dom : Domain Ω Γ) {x : Scalar Ω} {w : ℕ → Scalar Ω} {u : ℕ → H Ω}
    (hx : Tendsto w atTop (𝓝 x)) (hu : ∀ n, u n = recover dom (w n)) :
    Tendsto u atTop (𝓝 (recover dom x)) :=
  ((recover dom).continuous.continuousAt.tendsto.comp hx).congr fun n => (hu n).symm

theorem trace_estimate {F G : Correction J T} {e : Lp ℝ 2 (time T)}
    (he : ∀ᵐ t ∂time T, ∀ᵐ s ∂volume.restrict (Ico (0:ℝ) J),
      |F t s - G t s| ≤ ‖e t‖) :
    ‖F-G‖ ≤ ‖(MemLp.toLp (fun _ => (1:ℝ))
      (memLp_const (μ := volume.restrict (Ico (0:ℝ) J)) (p := 2) (1:ℝ)))‖ * ‖e‖ := by
  let hc := memLp_const (μ := volume.restrict (Ico (0:ℝ) J)) (p := 2) (1:ℝ)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he,Lp.coeFn_sub F G] with t ht hs
  rw [hs,Pi.sub_apply,mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ht,Lp.coeFn_sub (F t) (G t),hc.coeFn_toLp] with s hq hk hh
  rw [hk,Pi.sub_apply,hh,norm_one,mul_one,Real.norm_eq_abs]
  exact hq

theorem trace_limit {F : ℕ → Correction J T} {G : Correction J T}
    {e : ℕ → Lp ℝ 2 (time T)} (h : Tendsto e atTop (𝓝 0))
    (he : ∀ n, ∀ᵐ t ∂time T, ∀ᵐ s ∂volume.restrict (Ico (0:ℝ) J),
      |F n t s - G t s| ≤ ‖e n t‖) :
    Tendsto F atTop (𝓝 G) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc := memLp_const (μ := volume.restrict (Ico (0:ℝ) J)) (p := 2) (1:ℝ)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => trace_estimate (he n)) ?_
  simpa using h.norm.const_mul ‖hc.toLp _‖

end SingleControl.ImpulseData

