module
public import SingleControl.Theorems.CycleSchedule

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A single positive passage integral for all original cycles and parameters -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.ClearanceBridge.Playback (Cycles)
variable {C D : A → ℝ → ℝ} {ν : ℝ}

theorem between {f : ℝ → ℝ} (hf : Continuous f) (u v : ℝ) :
    (∫ t in u..v, f t) = Pulse.primitive f v - Pulse.primitive f u := by
  apply eq_sub_of_add_eq
  rw [add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)

/-- A division of a genuine reversal pair. The new seam is strictly
inside the incoming drive's time slot. The incoming and outgoing
*integrals* in the new division are exactly opposite. -/
structure Passage (η σ a b d : ℝ) (α : ℝ → ℝ) : Prop where
  seam : ∃ t ∈ Ioo a b, (∫ s in a..t, α s) = σ ∧ (∫ s in t..d, α s) = -σ
  zero : (∫ s in a..d, α s) = 0
  budget : ∀ t ∈ Icc a d, |∫ s in a..t, α s| < η

theorem passage (ha : 0 ≤ a) (hab : a < b) (hbd : b < d) (he : e+e < η)
    (hin : Piece a b w e α) (hout : Piece b d (-w) e β) (hs : σ ∈ Ioo 0 w) :
    Passage η σ a b d (α+β) := by
  have h := hin.add hout ha hab.le hbd.le
  have hf := h.smooth.continuous
  have hc : Continuous (Pulse.primitive (α+β)) :=
    intervalIntegral.continuous_primitive hf.intervalIntegrable 0
  have h₀ := h.prior ha le_rfl
  have h₁ : Pulse.primitive (α+β) b = w := by
    rw [Mesh.primitive_sum hin.smooth.continuous hout.smooth.continuous,
      hin.total,hout.prior (ha.trans hab.le) le_rfl,add_zero]
  have h₂ := h.total.trans (add_neg_cancel w)
  have hs' : σ ∈ Ioo (Pulse.primitive (α+β) a) (Pulse.primitive (α+β) b) := by
    rwa [h₀,h₁]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo hab.le hc.continuousOn hs'
  refine ⟨⟨t,ht,?_,?_⟩,?_,?_⟩
  · rw [between hf,h₀,ht',sub_zero]
  · rw [between hf,h₂,ht',zero_sub]
  · rw [between hf,h₂,h₀,sub_self]
  intro t ht
  rw [between hf,h₀,sub_zero]
  exact (h.bound _ ⟨ha.trans ht.1,ht.2⟩).trans_lt he

/-- Every old pair is kept with its actual two smooth controls and the
same time interval. The integral division uses one common positive
number. Its seam need not be chosen continuously in the parameter. -/
inductive Divided (η σ : ℝ) {A : Type} [TopologicalSpace A] :
    ℝ → ℝ → (A → ℝ → ℝ) → Prop
  | idle (hη : 0 < η) (a : ℝ) : Divided η σ a a (0 : A → ℝ → ℝ)
  | pair {a b d e : ℝ} {W : A → ℝ} {C D : A → ℝ → ℝ}
      (ha : 0 ≤ a) (hab : a < b) (hbd : b < d) (hc : Continuous W) (hw : ∀ i, σ < W i)
      (he : e+e < η) (hin : ∀ i, Piece a b (W i) e (C i)) (hout : ∀ i, Piece b d (-W i) e (D i))
      (cut : ∀ i, Passage η σ a b d (C i + D i)) :
      Divided η σ a d (C + D)
  | append {a b d : ℝ} {C D : A → ℝ → ℝ}
      (h : Divided η σ a b C) (h' : Divided η σ b d D) : Divided η σ a d (C + D)

variable [CompactSpace A]

/-- Compactness gives a strictly positive minimum over *all* parameters
for each of the finitely many original pairs, including very short legs. -/
theorem Train.divide (h : Train η a b C) :
    ∃ κ > 0, ∀ σ ∈ Ioo 0 κ, Divided η σ a b C := by
  induction h with
  | idle hη a => exact ⟨1,zero_lt_one,fun _ _ => .idle hη _⟩
  | pair ha hab hbd hc hw he hin hout =>
    obtain ⟨κ,hκ,_,_,hk⟩ := bounds hc hw
    refine ⟨κ,hκ,fun σ hs => .pair ha hab hbd hc (fun i => hs.2.trans_le (hk i).1)
      he hin hout (fun i => ?_)⟩
    exact passage ha hab hbd he (hin i) (hout i) ⟨hs.1,hs.2.trans_le (hk i).1⟩
  | append _ _ ih ih' =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨s,hs,h'⟩ := ih'
    refine ⟨min r s,lt_min hr hs,fun σ hσ =>
      (h σ ⟨hσ.1,hσ.2.trans_le (min_le_left _ _)⟩).append
        (h' σ ⟨hσ.1,hσ.2.trans_le (min_le_right _ _)⟩)⟩

open SingleControl.TransportBridge
variable {L : ℝ}

/-- The original smooth pairs, the new common integral division, and
the final cut refer to exactly the same physical control. -/
def EqualPassages (a b L η : ℝ) (C : A → ℝ → ℝ) : Prop :=
  ∃ σ ∈ Ioo 0 (η/2), ∃ r s : ℝ, a ≤ r ∧ r ≤ s ∧ s ≤ b ∧ ∃ γ δ,
    Train (η/2) r s γ ∧ Divided (η/2) σ r s γ ∧ Window s b L (η/2) δ ∧ ∀ i, C i = γ i + δ

theorem Schedule.passages (h : Schedule a b L η C) (hη : 0 < η) : EqualPassages a b L η C := by
  obtain ⟨r,s,hr,hs,hst,γ,δ,hγ,hδ,he⟩ := h.slots
  obtain ⟨κ,hκ,h⟩ := hγ.divide
  obtain ⟨σ,hσ,hσ'⟩ := exists_between (lt_min hκ (half_pos hη))
  exact ⟨σ,⟨hσ,hσ'.trans_le (min_le_right _ _)⟩,r,s,hr,hs,hst,γ,δ,
    hγ,h σ ⟨hσ,hσ'.trans_le (min_le_left _ _)⟩,hδ,he⟩

end SingleControl.ClearanceBridge.Vary.Common
