module
public import SingleControl.JointWallTail

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Simultaneous steering for bounded data with compact force restrictions -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


variable {P : Set (Data Ω T)} {D : Set (H Ω × (ℝ → H Ω))}


theorem LocalTraces.bounded_one (h : LocalTraces dom c Y φ)
    (hm : Elementary dom c Y φ) (hY : ProfileLift m Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (ha : 0 < a) (hd : 0 < d) (ht : a+d = T) (hba : b ≤ a)
    (hD : BoundedData T D) (hF : CompactTail a d D) (hη : 0 < η) :
    SteerTests dom m φ 1 T b η D := by
  subst T
  obtain ⟨P,hc,hs⟩ := compact_starts dom ha hd hD hF
  exact h.after_delay hm hY hφ hne ha hd hba hc hs hη

/-- Neither the initial velocities nor the initial restrictions of
the forces need compact closure. A common positive waiting time after
the start of the terminal force interval suffices. -/
theorem LocalTraces.bounded (h : LocalTraces dom c Y φ)
    (hm : Elementary dom c Y φ) (hY : ProfileLift m Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T)
    {s : ℝ} (hs : s ∈ Ico 0 T) (hD : BoundedData T D)
    (hF : CompactTail s (T-s) D) (hη : 0 < η) :
    SteerTests dom m φ ν T b η D := by
  have hT := hb.trans_lt hbt
  obtain ⟨a,ha,hat⟩ := exists_between (max_lt hbt hs.2)
  have ha' := hb.trans_lt ((le_max_left _ _).trans_lt ha)
  have htail := hF.later ((le_max_right _ _).trans ha.le) hat
  have hd := sub_pos.mpr hat
  apply physical_steer_tests hν hT
  exact h.bounded_one hm hY hφ hne (mul_pos hν ha') (mul_pos hν hd)
    (by rw [← mul_add,add_sub_cancel]) (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans ha.le) hν.le) (hD.reduced_data hν hT)
    (htail.reduced_data hν hd) hη

theorem LocalTraces.simultaneous (h : LocalTraces dom c Y φ)
    (hm : Elementary dom c Y φ) (hY : ProfileLift m Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T)
    {s : ℝ} (hs : s ∈ Ico 0 T) (hD : BoundedData T D)
    (hF : CompactTail s (T-s) D) (hη : 0 < η)
    {L : Type} [MetricSpace L] [CompactSpace L] (V : C(L,X Ω)) (he : 0 < ε) :
    Steer m φ ν T b η D V ε :=
  (h.bounded hm hY hφ hne hν hb hbt hs hD hF hη).compact V he

end SingleControl.JointWall
