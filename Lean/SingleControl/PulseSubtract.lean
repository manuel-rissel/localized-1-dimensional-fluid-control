module

public import SingleControl.PulseLocalTerminal
public import Boundary.FastFlux
public import Boundary.RotationIdentity
public import Boundary.CurlDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak flux increments of a passive packet through its jump
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T Δ K C t : ℝ} {s : Slot} {dom : Domain Ω Γ}
  {W P : ℝ → Scalar Ω} {R A : ℝ → H Ω}

/-- The value at the last time belongs to the next state. -/
def active (p : ι → Slot) (Q : ι → ℝ → Scalar Ω) (t : ℝ) :=
  ∑ i, (p i).window.indicator (Q i) t

def remainder (p : ι → Slot) (Q : ι → ℝ → Scalar Ω) (W : ℝ → Scalar Ω) (t : ℝ) :=
  W t - active p Q t

theorem active_off {Q : ι → ℝ → Scalar Ω} (ht : ∀ i, t ∉ (p i).window) :
    active p Q t = 0 :=
  Finset.sum_eq_zero (fun i _ => indicator_of_notMem (ht i) _)

theorem active_during (hp : Packed T Δ p) {Q : ι → ℝ → Scalar Ω} {i : ι}
    (ht : t ∈ (p i).window) : active p Q t = Q i t := by
  rw [active,Finset.sum_eq_single i,indicator_of_mem ht]
  · exact fun j _ hj => indicator_of_notMem (fun h => Set.disjoint_left.mp
      (hp.separated hj) h ht) _
  · simp

theorem remainder_zero (hp : Packed T Δ p) (Q : ι → ℝ → Scalar Ω) (W : ℝ → Scalar Ω) :
    remainder p Q W 0 = W 0 := by
  rw [remainder,active_off (fun i hi => (hp.afterZero i).not_gt hi.1),sub_zero]

theorem remainder_end (hp : Packed T Δ p) (Q : ι → ℝ → Scalar Ω) (W : ℝ → Scalar Ω) :
    remainder p Q W T = W T := by
  rw [remainder,active_off (fun i hi => (lt_irrefl T) (hp.inside i hi).2),sub_zero]

structure PassiveFlux (s : Slot) (P : ℝ → Scalar Ω) (A : ℝ → H Ω) : Prop where
  initial : P (s.stop-s.r^2) = 0
  motion : IntervalFlux (s.stop-s.r^2) s.stop P A
  square : MemLp A 2 (volume.restrict (Flux.times s.stop s.r))

theorem PassiveFlux.increment (a : PassiveFlux s P A) (h₀ : 0 ≤ s.stop-s.r^2)
    (q : TestSpace Ω) (_ht : 0 ≤ t) :
    ⟪testGrad Ω q,∫ r in Ioc 0 t ∩ Flux.times s.stop s.r, A r⟫_ℝ =
      ⟪q.val,s.window.indicator P t⟫_ℝ +
      (if s.stop ≤ t then ⟪q.val,P s.stop⟫_ℝ else 0) := by
  have hh := sub_lt_self s.stop (pow_pos s.pos 2)
  have he : volume.restrict (Ioc 0 t ∩ Flux.times s.stop s.r) =
      volume.restrict (Ioc (s.stop-s.r^2) (min t s.stop)) := by
    rw [Flux.times,← Measure.restrict_restrict measurableSet_Ioc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc,sup_eq_right.mpr h₀]
  rw [he]
  by_cases hs : s.stop ≤ t
  · have hm := a.motion q s.stop (right_mem_Icc.mpr hh.le)
    rw [a.initial,sub_zero,intervalIntegral.integral_of_le hh.le] at hm
    rw [min_eq_right hs,ite_eq_left hs,indicator_of_notMem (show t ∉ s.window from
      fun ht => hs.not_gt ht.2),inner_zero_right,zero_add,hm]
  rw [min_eq_left (not_le.mp hs).le,ite_eq_right hs,add_zero]
  by_cases hg : s.stop-s.r^2 < t
  · have hm := a.motion q t ⟨hg.le,(not_le.mp hs).le⟩
    rw [a.initial,sub_zero,intervalIntegral.integral_of_le hg.le] at hm
    rw [indicator_of_mem (show t ∈ s.window from ⟨hg,not_le.mp hs⟩),hm]
  · rw [indicator_of_notMem (show t ∉ s.window from fun h => hg h.1),
      Ioc_eq_empty_of_le (not_lt.mp hg),setIntegral_empty,inner_zero_right,inner_zero_right]

end SingleControl.Pulse.Cartesian
