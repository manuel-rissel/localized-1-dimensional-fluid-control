module
public import SingleControl.JointWallHamilton

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The part of a time slot remaining after one operation -/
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


variable {ψ : Plane → ℝ} {f g : Plane → Plane} {J : Update Ω}


variable {s : ℝ}

theorem coast_admissible (ha : 0 ≤ a) (hs : 0 ≤ s) (hsd : s ≤ d) (hη : 0 < η)
    (h : Admissible (a+s) a η α) : Admissible (a+d) a η α := by
  simpa using append ha (le_add_of_nonneg_right hs) (add_le_add_right hsd a) h
    ((silent Unit hη _ _).valid ())

theorem coast (hs : 0 ≤ s) (hsd : s < d) (hη : 0 < η) (hα : Admissible (a+s) a η α)
    (h : Acts dom c Y φ a (a+s) F α x q)
    (hg : Gap 1 (d-s) (fun t => F (a+(s+t))) (recover dom q) z) :
    Acts dom c Y φ a (a+d) F α x z := by
  have hg' : Gap 1 (d-s) (fun t => F (a+s+t)) (recover dom q) z := by
    simpa only [add_assoc] using hg
  have hh := free_acts dom c Y φ (F := F) (sub_pos.mpr hsd) hg'
  rw [add_assoc,add_sub_cancel] at hh
  simpa using h.append hα ((silent Unit hη _ _).valid ()) (le_add_of_nonneg_right hs)
    (add_le_add_right hsd.le a) hh

theorem velocity_tolerance (dom : Domain Ω Γ) (he : 0 < ε) :
    ∃ ρ > 0, ∀ x y, ‖x-y‖ < ρ → ‖recover dom x - recover dom y‖ < ε := by
  have hp := add_pos_of_nonneg_of_pos (factor_nonneg dom) zero_lt_one
  refine ⟨ε/(Injection.factor dom+1),div_pos he hp,?_⟩
  intro x y h
  rw [recover_dist]
  exact (rec_bound dom _).trans_lt
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀' hp).mp h))

/-- The same operation length is charged to all incoming data. The
velocity error is read immediately after that operation and before
the exact, positive free evolution to the end of the slot. -/
theorem Quick.slot {R : Scalar Ω → Scalar Ω} (h : Quick dom c Y φ R)
    (ha : 0 < a) (hd : 0 < d) (ht : a+d ≤ T) (hη : 0 < η) (he : 0 < ε)
    [CompactSpace K] [T2Space K] (X : C(K,Scalar Ω)) (f : C(K,Drive Ω T)) :
    ∃ α, Admissible (a+d) a η α ∧ ∃ Z : C(K,Scalar Ω), ∃ s ∈ Ico 0 ε,
      ∀ k, Acts dom c Y φ a (a+d) (f k) α (recover dom (X k)) (Z k) ∧
        ∃ v : Solenoidal Ω, ‖v-recover dom (R (X k))‖ < ε ∧
          Gap 1 (d-s) (fun t => f k (a+(s+t))) v (Z k) := by
  obtain ⟨ρ,hρ,hv⟩ := velocity_tolerance dom he
  obtain ⟨s,hs,α,hα,U,hU⟩ := h T a (min ε d) η ρ ha (lt_min he hd)
    ((add_le_add_right (min_le_right _ _) _).trans ht) hη hρ K X f
  have hs' := lt_min_iff.mp hs.2
  obtain ⟨W,hW⟩ := shifted_continuous dom zero_lt_one (sub_pos.mpr hs'.2) ha.le hs.1
    (show a + (s + (d-s)) ≤ T by rwa [add_sub_cancel])
  let D := fun k => (recover dom (U k),f k)
  have hc : Continuous D :=
    ((recover dom).continuous.comp U.continuous).prodMk f.continuous
  refine ⟨α,coast_admissible ha.le hs.1 hs'.2.le hη hα,
    ⟨fun k => W (D k),W.continuous.comp hc⟩,s,⟨hs.1,hs'.1⟩,?_⟩
  intro k
  exact ⟨coast hs.1 hs'.2 hη hα (hU k).1 (hW (D k)),_,hv _ _ (hU k).2,hW (D k)⟩

end SingleControl.JointWall
