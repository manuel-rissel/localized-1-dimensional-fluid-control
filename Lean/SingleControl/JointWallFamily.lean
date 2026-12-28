module
public import SingleControl.JointWallDelay

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Common free tails for compact smooth control families -/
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


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


variable {J : Set ℝ} {L : Type} [TopologicalSpace L] {B : L → ℝ → ℝ}


theorem background (hd : ∀ k, ContDiff ℝ ∞ (A k)) (hc : IsCompact J) (hj : J ⊆ Ioo 0 d)
    (hs : ∀ k, tsupport (A k) ⊆ J)
    (ht : ∀ n : ℕ, Continuous (fun i : K × ℝ => iteratedDeriv n (A i.1) i.2)) :
    Cone.Background d d J A := by
  have hi : J ⊆ Ioo (d-d) d := by rwa [sub_self]
  exact ⟨fun k => ⟨hd k,hc.of_isClosed_subset (isClosed_tsupport _) (hs k),
    (hs k).trans hi⟩,hc,hi,hs,ht⟩

theorem silent_background (K : Type) [TopologicalSpace K] (d : ℝ) :
    Cone.Background d d ∅ (fun _ : K => 0) :=
  background (fun _ => contDiff_const) isCompact_empty (empty_subset _) (by simp)
    (silent K zero_lt_one 0 d).joint

theorem background_free (hd : 0 < d) (h : Cone.Background d d J A) :
    ∃ b ∈ Ico 0 d, ∀ k t, b ≤ t → A k t = 0 := by
  have hi := h.inner
  rw [sub_self] at hi
  obtain ⟨b,hb,hb',hr⟩ : ∃ b, 0 ≤ b ∧ b < d ∧ ∀ t ∈ J, t < b := by
    rcases J.eq_empty_or_nonempty with hj|hj
    · exact ⟨0,le_rfl,hd,by simp [hj]⟩
    obtain ⟨r,hj',hm⟩ := h.compact.exists_isMaxOn hj continuous_id.continuousOn
    obtain ⟨b,hb,hb'⟩ := exists_between (hi hj').2
    exact ⟨b,((hi hj').1.trans hb).le,hb',fun t ht => (hm ht).trans_lt hb⟩
  exact ⟨b,⟨hb,hb'⟩,fun k t ht => Function.notMem_support.mp fun hn =>
    (hr t (h.common k (subset_tsupport _ hn))).not_ge ht⟩

theorem valid_family (h : Cone.Background d d J A)
    (hz : ∀ k, Pulse.primitive (A k) d = 0)
    (hp : ∀ k t, |Pulse.primitive (A k) t| < η) : Family K d 0 η A := by
  have hi := h.inner
  rw [sub_self] at hi
  exact ⟨fun k => ⟨(h.valid k).smooth,(h.valid k).compact,(h.common k).trans hi,
    hz k,fun t _ => hp k t⟩,⟨J,h.compact,hi,h.common⟩,h.joint⟩

end SingleControl.JointWall
