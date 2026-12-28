module
public import SingleControl.CalibrationPrefix
public import SingleControl.PulseVariableGraph
public import SingleControl.PulseVariableTerminal
public import SingleControl.ConeVelocityDistance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Passing a masked background through the integrated weak equation -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {T t K C M : ℝ} {l : VelocityInterpolation Ω K}
  {B B' : V Ω T →L[ℝ] Load Ω T} {d : Lp ℝ 2 (time T)}

theorem cauchy_norm (d : Lp ℝ 2 (time T)) (v : V Ω T) :
    (∫ t in Icc 0 T, ‖d t‖*‖v t‖) ≤ ‖d‖*‖v‖ := by
  have he := cauchy_abs (Lp.memLp d).norm (Lp.memLp v).norm
  simp only [abs_of_nonneg (norm_nonneg _),← Lp.norm_sq_eq_integral_norm_sq,
    sqrt_sq (norm_nonneg _)] at he
  rw [sqrt_sq (norm_nonneg v)] at he
  exact he

theorem drift_integral (hd : DriftDistance B B' d)
    (ht : t ∈ Icc 0 T) (v : V Ω T) (z : X Ω) :
    |∫ r in (0:ℝ)..t, (B v - B' v) r z| ≤
      (‖curl Ω‖*‖val Ω z‖)*(‖d‖*‖v‖) := by
  let c := ‖curl Ω‖*‖val Ω z‖
  have hc : 0 ≤ c := by unfold c; positivity
  have hi : IntegrableOn (fun r => c*(‖d r‖*‖v r‖)) (Icc 0 T) :=
    ((Lp.memLp d).norm.integrable_mul (Lp.memLp v).norm).const_mul _
  have hs : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  rw [intervalIntegral.integral_of_le ht.1,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mono_set hs) ?_).trans ?_
  · apply ae_restrict_of_ae_restrict_of_subset hs
    filter_upwards [hd v,Lp.coeFn_sub (B v) (B' v)] with r hr h
    rw [h,Pi.sub_apply,sub_apply,Real.norm_eq_abs]
    exact (hr z).trans_eq (by unfold c; ring)
  refine (setIntegral_mono_set hi (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun _ => @hs _)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (cauchy_norm d v) hc

theorem drift_vanishes (dom : Domain Ω Γ) {u : ℕ → V Ω T}
    {D : ℕ → V Ω T →L[ℝ] Load Ω T} {e : ℕ → Lp ℝ 2 (time T)}
    (hd : ∀ n, DriftDistance (D n) B (e n)) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n, ‖(curl Ω).compLpL 2 (time T) (u n)‖ ≤ M)
    (ht : t ∈ Icc 0 T) (z : X Ω) :
    Tendsto (fun n => ∫ r in (0:ℝ)..t, (D n (u n) - B (u n)) r z) atTop (𝓝 0) := by
  have hi : 0 ≤ inverseNorm dom := by unfold inverseNorm; positivity
  refine squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n =>
    ‖curl Ω‖*‖val Ω z‖*(‖e n‖*(inverseNorm dom*M))) atTop (𝓝 0) from by
      simpa using ((he.norm.mul_const (inverseNorm dom*M)).const_mul (‖curl Ω‖*‖val Ω z‖)))
  rw [Real.norm_eq_abs]
  refine (drift_integral (hd n) ht (u n) z).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((inverse_time dom _).trans (mul_le_mul_of_nonneg_left (hb n) hi))
    (norm_nonneg _)) (by positivity)

theorem masked_distance (Y : H Ω) (hY : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ C)
    {a : ℝ → ℝ} {a' : ℕ → ℝ → ℝ} {b : Lp ℝ 2 (time T)} {b' : ℕ → Lp ℝ 2 (time T)}
    {L : ℝ → Scalar Ω →L[ℝ] H Ω} {L' : ℕ → ℝ → Scalar Ω →L[ℝ] H Ω}
    {D : ℕ → V Ω T →L[ℝ] Load Ω T}
    (hl : Multiplies T (fun t => a t • Y) L)
    (hl' : ∀ n, Multiplies T (fun t => a' n t • Y) (L' n))
    (hb : Transported B L) (hb' : ∀ n, Transported (D n) (L' n))
    (ha : ⇑b =ᵐ[time T] a) (ha' : ∀ n, ⇑(b' n) =ᵐ[time T] a' n) (hh : Tendsto b' atTop (𝓝 b)) :
    ∃ e : ℕ → Lp ℝ 2 (time T), Tendsto e atTop (𝓝 0) ∧ ∀ n, DriftDistance (D n) B (e n) := by
  let e (n : ℕ) := C • ((Lp.memLp (b' n - b)).norm.toLp _)
  have he (n : ℕ) : ⇑(e n) =ᵐ[time T] fun t => C*‖(b' n-b) t‖ := by
    filter_upwards [Lp.coeFn_smul C ((Lp.memLp (b' n - b)).norm.toLp _),
      (Lp.memLp (b' n-b)).norm.coeFn_toLp] with t ht hv
    exact ht.trans (by simp only [Pi.smul_apply,hv,smul_eq_mul])
  refine ⟨e,?_,?_⟩
  · have hn (n : ℕ) : ‖e n‖ = ‖C‖*‖b' n-b‖ := by
      unfold e
      rw [norm_smul]
      congr 1
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [Lp.norm_sq_eq_integral_norm_sq,Lp.norm_sq_eq_integral_norm_sq]
      exact integral_congr_ae (((Lp.memLp (b' n-b)).norm.coeFn_toLp).mono fun t ht =>
        by simp only [ht,norm_norm])
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,hn]
    simpa using ((hh.sub_const b).norm.const_mul ‖C‖)
  intro n
  apply (hb' n).distance hb (hl' n) hl
  filter_upwards [he n,ha,ha' n,Lp.coeFn_sub (b' n) b] with t ht h h' h₁
  filter_upwards [hY,Lp.coeFn_smul (a' n t) Y,Lp.coeFn_smul (a t) Y] with x hx h₂ h₃
  rw [h₂,h₃,Pi.smul_apply,Pi.smul_apply,← sub_smul,norm_smul,ht,h₁,Pi.sub_apply,h,h',mul_comm C]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

end SingleControl.Calibration
