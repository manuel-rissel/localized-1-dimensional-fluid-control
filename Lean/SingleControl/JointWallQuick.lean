module
public import SingleControl.JointWallEndpoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Composition and closure of short physical rearrangements -/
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


/-- A common scalar signal on an arbitrarily short interval.
The input vorticity and the force can vary together. -/
def Quick (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (R : Scalar Ω → Scalar Ω) : Prop :=
  ∀ (T a d η ε : ℝ), 0 < a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
    ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
      ∀ (X : C(K,Scalar Ω)) (f : C(K,Drive Ω T)),
        ∃ s ∈ Ico 0 d, ∃ α, Admissible (a+s) a η α ∧
          ∃ Z : C(K,Scalar Ω), ∀ k, Acts dom c Y φ a (a+s) (f k) α
            (recover dom (X k)) (Z k) ∧ ‖Z k - R (X k)‖ < ε

variable {R S : Scalar Ω → Scalar Ω}

theorem quick_id (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ) :
    Quick dom c Y φ id := by
  intro T a d η ε _ hd _ hη he K _ _ _ X f
  exact ⟨0,⟨le_rfl,hd⟩,0,(silent Unit hη a _).valid (),X,fun k =>
    ⟨fun U _ hx => by rwa [add_zero],by simpa using he⟩⟩

theorem Quick.comp (hS : Quick dom c Y φ S) (hR : Quick dom c Y φ R)
    (hs : ∀ x y, ‖S x - S y‖ ≤ ‖x-y‖) : Quick dom c Y φ (S ∘ R) := by
  intro T a d η ε ha hd ht hη he K _ _ _ X f
  obtain ⟨r,hr,α,hα,Z,hZ⟩ := hR T a (d/2) η (ε/2) ha (half_pos hd)
    (by linarith) hη (half_pos he) K X f
  have har : 0 < a+r := by linarith [hr.1]
  obtain ⟨s,hs',β,hβ,W,hW⟩ := hS T (a+r) (d/2) η (ε/2) har (half_pos hd)
    (by linarith [hr.2]) hη (half_pos he) K Z f
  have hab := le_add_of_nonneg_right (a := a) hr.1
  have hbt := le_add_of_nonneg_right (a := a+r) hs'.1
  refine ⟨r+s,⟨add_nonneg hr.1 hs'.1,by linarith [hr.2,hs'.2]⟩,
    α+β,by rw [← add_assoc]; exact append ha.le hab hbt hα hβ,W,?_⟩
  intro k
  rw [← add_assoc]
  exact ⟨(hZ k).1.append hα hβ hab hbt (hW k).1,
    (norm_sub_le_norm_sub_add_norm_sub _ (S (Z k)) _).trans_lt
      ((add_lt_add (hW k).2 ((hs _ _).trans_lt (hZ k).2)).trans_eq (add_halves ε))⟩

theorem quick_closure (h : ∀ P : Set (Scalar Ω), IsCompact P → ∀ ε > 0,
    ∃ S, Quick dom c Y φ S ∧ ∀ x ∈ P, ‖S x-R x‖ < ε) :
    Quick dom c Y φ R := by
  intro T a d η ε ha hd ht hη he K _ _ _ X f
  obtain ⟨S,hS,hs⟩ := h _ (isCompact_range X.continuous) _ (half_pos he)
  obtain ⟨s,hs',α,hα,Z,hZ⟩ := hS T a d η (ε/2) ha hd ht hη (half_pos he) K X f
  exact ⟨s,hs',α,hα,Z,fun k => ⟨(hZ k).1,
    (norm_sub_le_norm_sub_add_norm_sub _ (S (X k)) _).trans_lt
      ((add_lt_add (hZ k).2 (hs _ (mem_range_self k))).trans_eq (add_halves ε))⟩⟩

end SingleControl.JointWall
