module

public import SingleControl.CollarNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Scaled velocity comparisons on the closed fluid up to the wall
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

variable {P : Projection w z f R} {K C : ℝ} {x x₀ : Plane} {A : Action w f Ω}

theorem model_continuous (l : Leg U) (b : Plane) : Continuous (l.velocity b) := by
  have he := funext (SingleControl.CollarWave.Basis.formula l b)
  rw [he]
  have h₁ := (trig_smooth (l.n:ℝ) l.sine).continuous
  have h₂ := (smooth_deriv (trig_smooth (l.n:ℝ) l.sine)).continuous
  unfold SingleControl.CollarWave.Basis.modeField SingleControl.CollarWave.Basis.osc
    SingleControl.CollarWave.Basis.damp
  fun_prop

theorem Suitable.speed_closed (a : Suitable P h K l A) (hx : x ∈ closure Ω) :
    ‖A.flow.Z x‖ ≤ K*h :=
  le_on_closure a.speed A.flow.smooth.continuous.norm.continuousOn continuousOn_const hx

theorem Projection.closed_depth (P : Projection w z f R) (b : Band f Ω E δ R)
    (hh : 0 < h) (hx : x ∈ closure Ω) (hr : x ∈ shell f (R/4)) :
    0 ≤ (P.scaled h x).2 := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ho := (b.shrink (r := R/4) (by linarith [b.positive]) (by linarith [b.positive])).shell_open
  have hc : Continuous (fun x => (P.scaled h x).2) :=
    ((continuous_const (y := h⁻¹)).smul P.smP.continuous).snd
  apply ge_of_tendsto (hc.continuousAt.continuousWithinAt (s := Ω) (x := x))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hr)] with y hy hs
  exact ((P.side b hh hs).mp hy).le

theorem Suitable.frozen_bound (a : Suitable P h K l A)
    (b : Band f Ω E δ R) (hh : 0 < h) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Ω) (hx : x ∈ closure Ω) (hr : x ∈ shell f (R/4))
    (hd : dist x x₀ ≤ C*h) :
    dist (P.rate h A.flow.Z x) (l.velocity (P.B x₀) (P.scaled h x)) ≤ (K+K*C)*h := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ho := (b.shrink (r := R/4) (by linarith [b.positive]) (by linarith [b.positive])).shell_open
  have hc : Continuous (P.rate h A.flow.Z) :=
    (continuous_const (y := h⁻¹)).smul ((P.smP.continuous_fderiv (by simp)).clm_apply A.flow.smooth.continuous)
  have hc' : Continuous (fun x => l.velocity (P.B x₀) (P.scaled h x)) :=
    (model_continuous _ _).comp ((continuous_const (y := h⁻¹)).smul P.smP.continuous)
  have hv : Continuous (fun y => K*h + K*dist y x₀) := by fun_prop
  refine le_trans (b := K*h+K*dist x x₀) ?_
    ((add_le_add_right (mul_le_mul_of_nonneg_left hd hK) _).trans_eq (by ring))
  apply le_of_tendsto_of_tendsto
    ((hc.dist hc').continuousAt.continuousWithinAt (s := Ω) (x := x))
    (hv.continuousAt.continuousWithinAt (s := Ω) (x := x))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hr)] with y hy hs
  have h₀ := ((P.side b hh hs).mp hy).le
  have he := a.stable y hy x₀ hx₀ _ _ h₀ h₀
  rw [dist_self,add_zero] at he
  exact (dist_triangle _ (P.localModel l h y) _).trans
    (add_le_add (by rw [dist_eq_norm];exact a.wave y hy hs) he)

end SingleControl.CollarWave
