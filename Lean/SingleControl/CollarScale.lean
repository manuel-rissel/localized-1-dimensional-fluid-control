module

public import SingleControl.CollarTrig
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common positive smooth extension of the normal scale for a finite word
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 600000

open WavePacket WavePacket.Word

/-- Wall speed and profile in oriented arclength, regular over the open band. -/
structure Wall (L : ℝ) (U : Set ℝ) where
  q : ℝ → ℝ
  φ : ℝ → ℝ
  smooth_q : ContDiff ℝ ∞ q
  smooth_φ : ContDiff ℝ ∞ φ
  repeat_q : Function.Periodic q L
  repeat_φ : Function.Periodic φ L
  regular : ∀ s, q s ∈ U → deriv q s ≠ 0
  op : IsOpen U
  pos : U ⊆ Ioi 0

structure Scale (L : ℝ) where
  ρ : ℝ → ℝ
  pos : ∀ s, 0 < ρ s
  smooth : ContDiff ℝ ∞ ρ
  period : Function.Periodic ρ L

variable {L : ℝ} {U K : Set ℝ} {p : ℝ → ℝ}

theorem slow_zero (a : Slow U) {x : ℝ} (hx : x ∉ U) : a x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (a.inside h))

theorem finite_support (w : List (Leg U)) :
    ∃ S, IsCompact S ∧ S ⊆ U ∧ ∀ l ∈ w, tsupport l.a.toFun ⊆ S := by
  induction w with
  | nil => exact ⟨∅,isCompact_empty,empty_subset _,by simp⟩
  | cons l w ih =>
    obtain ⟨S,hc,hs,hh⟩ := ih
    refine ⟨tsupport l.a.toFun ∪ S,l.a.compact.union hc,union_subset l.a.inside hs,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|h
    · exact subset_union_left
    · exact (hh k h).trans subset_union_right

namespace Wall

variable (w : Wall L U)

def Matches (z : Scale L) (K : Set ℝ) := ∀ s, w.q s ∈ K → z.ρ s = |deriv w.q s|

def weight (s : ℝ) := w.φ s * deriv w.q s * |deriv w.q s|

def frozen (s : ℝ) : Plane := (w.weight s,w.q s)

def location (h s d : ℝ) : Plane := (w.q s/h, |deriv w.q s| *d/h)

theorem regularize (hc : IsCompact K) (hs : K ⊆ U) : ∃ z : Scale L, w.Matches z K := by
  obtain ⟨a,ha,_⟩ := slow_cutoff w.op hc hs
  let g := fun s => (deriv w.q s)^2 + (1 - a (w.q s))^2
  have hg : ∀ s, 0 < g s := by
    intro s
    by_cases h : w.q s ∈ U
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (w.regular s h)) (sq_nonneg _)
    simp [g,slow_zero a h]
    positivity
  have hd : ContDiff ℝ ∞ g := ((smooth_deriv w.smooth_q).pow 2).add
    ((contDiff_const.sub (a.smooth.comp w.smooth_q)).pow 2)
  have he : Function.Periodic (fun s => Real.sqrt (g s)) L := fun s => by
    simp only [g,w.repeat_q s,periodic_deriv w.repeat_q s]
  refine ⟨⟨_,fun s => Real.sqrt_pos.mpr (hg s),hd.sqrt (fun x => (hg x).ne'),he⟩,?_⟩
  intro s hs
  change Real.sqrt (g s) = _
  simp [g,(ha _ hs).self_of_nhds,Real.sqrt_sq_eq_abs]

theorem word_scale (hc : IsCompact K) (hs : K ⊆ U) (A : List (Leg U)) :
    ∃ z : Scale L, w.Matches z K ∧ ∀ l ∈ A, w.Matches z (tsupport l.a.toFun) := by
  obtain ⟨S,hs',hu,he⟩ := finite_support A
  obtain ⟨z,hz⟩ := w.regularize (hc.union hs') (union_subset hs hu)
  exact ⟨z,fun s h => hz s (Or.inl h),fun l hl s h => hz s (Or.inr (he l hl h))⟩

end Wall
end SingleControl.CollarWave
