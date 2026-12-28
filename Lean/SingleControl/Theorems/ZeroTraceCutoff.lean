module
public import SingleControl.Theorems.ZeroTraceEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Recovering a constant effective trace on an arbitrary time interval -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.ZeroTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ α : ℝ → ℝ} {T M : ℝ}
    {l : VelocityInterpolation Ω M} {g : Signals c T}
    {w : V Ω T} {U : ℝ → H Ω}


theorem smooth_cutoff (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ α, Control T T α ∧ (∫ t, (α t - 1)^2 ∂time T) < ε^2 := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < min (T/2) (ε^2/2) by positivity)
  obtain ⟨hd,he⟩ := lt_min_iff.mp hδ'
  let a : ContDiffBump (T/2) := ⟨T/2-δ,T/2-δ/2,sub_pos.mpr hd,by linarith⟩
  have hs : tsupport a ⊆ Ioo (T-T) T := by
    rw [a.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
    change -(T/2-δ/2) ≤ x-T/2 ∧ x-T/2 ≤ T/2-δ/2 at hx
    constructor <;> linarith
  refine ⟨a,⟨a.contDiff,a.hasCompactSupport,hs⟩,?_⟩
  let f := fun t => (a t - 1)^2
  have hc : Continuous f := (a.continuous.sub continuous_const).pow 2
  have hi (x y) : IntervalIntegrable f volume x y := hc.intervalIntegrable x y
  have hm (x y : ℝ) (hxy : x ≤ y) : (∫ t in x..y, f t) ≤ y-x := by
    have hle (t) : f t ≤ 1 := by
      dsimp [f]
      nlinarith [a.nonneg' t,show a t ≤ 1 from a.le_one]
    refine (intervalIntegral.integral_mono_on hxy (hi x y) (intervalIntegrable_const (c := (1:ℝ)))
      (fun t _ => hle t)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
  have hz : (∫ t in δ..T-δ, f t) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (show δ ≤ T-δ by linarith)]
    intro x hx
    have hx' : x ∈ Metric.closedBall (T/2) a.rIn := by
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      change -(T/2-δ) ≤ x-T/2 ∧ x-T/2 ≤ T/2-δ
      constructor <;> linarith [hx.1,hx.2]
    simp only [f,a.one_of_mem_closedBall hx',sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow]
  change (∫ t in Icc 0 T, f t) < ε^2
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT.le,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ T),
    ← intervalIntegral.integral_add_adjacent_intervals (hi δ (T-δ)) (hi (T-δ) T),hz,zero_add]
  exact (add_le_add (hm 0 _ hδ.le) (hm _ T (sub_le_self _ hδ.le))).trans_lt (by linarith)

end SingleControl.Theorems.ZeroTrace
