module

public import SingleControl.CollarStable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Physical leg clocks and open collar continuation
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

open Metric

theorem Band.shrink (b : Band f Ω E δ R) {r : ℝ} (hr : 0 < r) (hle : r ≤ R) :
    Band f Ω E δ r where
  tube := b.tube
  regular := b.regular
  positive := hr
  small := hle.trans_lt b.small
  jac s d hd := b.jac s d (hd.trans hle)
  side s d hd := b.side s d (hd.trans hle)
  embedding := by
    apply b.embedding.mono
    intro y hy
    exact ⟨hy.1,Icc_subset_Icc (neg_le_neg hle) hle hy.2⟩

theorem Band.margin (b : Band f Ω E δ R) :
    ∃ r > 0, ∀ x ∈ inner f (R/8), ∀ y, dist y x < r → y ∈ shell f (R/4) := by
  have hb := b.shrink (r := R/4) (by linarith [b.positive]) (by linarith [b.positive])
  obtain ⟨r,hr,hs⟩ := (inner_compact f (R/8)).exists_thickening_subset_open
    hb.shell_open (inner_shell f (by linarith [b.positive]))
  exact ⟨r,hr,fun x hx y hy => hs (mem_thickening_iff.mpr ⟨x,hx,hy⟩)⟩

theorem Projection.side (P : Projection w z f R) (b : Band f Ω E δ R) (hh : 0 < h)
    {x : Plane} (hx : x ∈ shell f (R/4)) : x ∈ Ω ↔ 0 < (P.scaled h x).2 := by
  obtain ⟨⟨s,d⟩,⟨_,hd⟩,rfl⟩ := hx
  have hr := abs_lt.mpr hd
  change f.chart s d ∈ Ω ↔ 0 < (P.scaled h (f.chart s d)).2
  rw [b.side s d (by linarith [b.positive]),P.scale_chart h s d hr]
  exact ((div_pos_iff_of_pos_right hh).trans (mul_pos_iff_of_pos_left (z.pos s))).symm

/-- A first exit is impossible if each half-open safe prefix forces a
safe endpoint. The prefix condition at t = 0 is empty. -/
theorem continue_open {S : Set ℝ} (hs : IsOpen S)
    (step : ∀ t ∈ Icc (0:ℝ) 1, Ico 0 t ⊆ S → t ∈ S) : Icc 0 1 ⊆ S := by
  intro t ht
  by_contra he
  have hc := (isCompact_Icc (a := 0) (b := (1:ℝ))).inter_right hs.isClosed_compl
  obtain ⟨r,hr,hmin⟩ := hc.exists_isMinOn ⟨t,ht,he⟩ continuous_id.continuousOn
  apply hr.2
  apply step _ hr.1
  intro u hu
  by_contra h
  exact hu.2.not_ge (hmin (show u ∈ Icc (0:ℝ) 1 ∩ Sᶜ from ⟨⟨hu.1,hu.2.le.trans hr.1.2⟩,h⟩))

namespace Action

variable (A : Action w f Ω)

def path (r : ℝ) (x : Plane) (t : ℝ) : Plane := A.flow.Φ (r*t) x

theorem start (r : ℝ) (x : Plane) : A.path r x 0 = x := by
  rw [path,mul_zero,A.flow.identity]

theorem derivative (r : ℝ) (x : Plane) (t : ℝ) :
    HasDerivAt (A.path r x) (r • A.flow.Z (A.path r x t)) t := by
  exact ((A.flow.curve x (r*t)).scomp t ((hasDerivAt_id' t).const_mul r)).congr_deriv
    (by rw [mul_one]; rfl)

theorem continuous (r : ℝ) (x : Plane) : Continuous (A.path r x) :=
  continuous_iff_continuousAt.mpr (fun t => (A.derivative r x t).continuousAt)

theorem scaled_deriv (P : Projection w z f R) (h r : ℝ) (x : Plane) (t : ℝ) :
    HasDerivAt (fun t => P.scaled h (A.path r x t))
      (r • P.rate h A.flow.Z (A.path r x t)) t := by
  have h₁ := ((P.smP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (A.derivative r x t)).const_smul h⁻¹
  exact h₁.congr_deriv (by rw [map_smul,smul_comm]; rfl)

theorem travel {h K r t : ℝ} {x : Plane} (hr : |r| ≤ 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hh : 0 < h) (hK : 0 ≤ K)
    (hv : ∀ u ∈ Ico 0 t, ‖A.flow.Z (A.path r x u)‖ ≤ K*h) :
    dist (A.path r x t) x ≤ K*h := by
  have hp := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := t) (f' := fun u => r • A.flow.Z (A.path r x u))
    (C := K*h) (fun u _ => (A.derivative r x u).hasDerivWithinAt)
    (fun u hu => by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (hv u hu))
    t (right_mem_Icc.mpr ht.1)
  rw [A.start,← dist_eq_norm,sub_zero] at hp
  exact hp.trans (mul_le_of_le_one_right (by positivity) ht.2)

end Action
end SingleControl.CollarWave
