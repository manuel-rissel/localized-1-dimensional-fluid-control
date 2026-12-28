module
public import SingleControl.Theorems.PriorTrack

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weak energy stability with pointwise compact support -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open SingleControl.Reversal SingleControl.Pulse SingleControl.TransportBridge
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {a b d e t T κ δ σ w η ε L ν : ℝ} {A : Type} [TopologicalSpace A]
  {C D : A → ℝ → ℝ} {α β χ : ℝ → ℝ}

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ : ℝ → ℝ} {K : Type} [TopologicalSpace K] {B D' : K → ℝ → ℝ}

variable {M : ℝ} {l : VelocityInterpolation Ω M}
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {Z : C(K,Scalar Ω)} [CompactSpace K]

theorem Track.point_estimate (q : Track dom c Y φ l b X F B) (hY : ProfileLift p Y)
    (hb : b ∈ Ico 0 T) (hB : PointControls T B) :
    ∃ N > 0, ∀ {D : K → ℝ → ℝ} (w : Track dom c Y φ l b X F D),
      PointControls T D → (∀ k t, |D k t| ≤ |B k t|) →
      ∀ k (d : Lp ℝ 2 (time T)),
        VelocityDistance (fun t => D k t • Y) (fun t => B k t • Y) d →
        ‖(w.value k).val - (q.value k).val‖ ≤
          N*(wall_difference dom c T (w.trace k) (q.trace k) + ‖d‖) := by
  refine q.reference.elim ?_
  intro R hR
  obtain ⟨V,hV,hv⟩ := point_drift dom hY hB
  refine (solution_estimate dom hb l V R hV).elim ?_
  intro N hn
  refine ⟨N,hn.1,?_⟩
  intro D w hD hd k d hdist
  rw [← w.reads,← q.reads]
  exact hn.2 (w.solves k) (q.solves k)
    (hv k _ ((hD.valid k).smooth).continuous (hd k))
    (hv k _ ((hB.valid k).smooth).continuous (fun _ => le_rfl)) hdist
    (hR k).1 (hR k).2.1 (hR k).2.2

theorem Track.point_modulus (q : Track dom c Y φ l b X F B) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hb : b ∈ Ico 0 T) (hB : PointControls T B) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {D : K → ℝ → ℝ} (w : Track dom c Y φ l b X F D),
      PointControls T D → (∀ k t, |D k t| ≤ |B k t|) →
      (∀ k, (∫ t, (D k t - B k t)^2 ∂time T) < ρ^2) →
      ∀ k, dist (q.value k) (w.value k) < ε := by
  obtain ⟨L,hL,h⟩ := q.point_estimate hY hb hB
  obtain ⟨N,hN,hn⟩ := input_modulus dom hY hφ T
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (show 0 < ε/(L*N) by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro D w hD hd hdiff k
  obtain ⟨d,hdist,hb'⟩ := hn _ _ _ _ ((hD.valid k).smooth).continuous ((hB.valid k).smooth).continuous
    (w.sample k) (q.sample k) ρ hρ (hdiff k)
  rw [dist_comm,Subtype.dist_eq,dist_eq_norm]
  refine (h w hD hd k d hdist).trans_lt ((mul_le_mul_of_nonneg_left hb' hL.le).trans_lt ?_)
  rw [← mul_assoc,mul_comm]
  exact (lt_div_iff₀ (mul_pos hL hN)).mp hρ'

/-- This is a perturbation of a physical solution. We first compare
the actual weak velocities at the start of the free tail, then use
the common free evolution to compare the strong terminal vorticities. -/
theorem point_response_modulus (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) (hT : 0 < T)
    (hfree : ∃ b ∈ Ico 0 T, ∀ k t, b ≤ t → B k t = 0)
    (hB : PointControls T B) (hZ : Response dom p φ 1 T X F B Z) (he : 0 < ε) :
    ∃ ρ > 0, ∀ D : K → ℝ → ℝ, PointControls T D →
      (∀ k t, |D k t| ≤ |B k t|) →
      (∀ k, (∫ t, (D k t - B k t)^2 ∂time T) < ρ^2) →
      ∃ W : C(K,Scalar Ω), Response dom p φ 1 T X F D W ∧
        ∀ k, ‖W k - Z k‖ < ε := by
  obtain ⟨b,hb,hoff⟩ := hfree
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨q⟩ := point_track dom hY hφ l hb X F hB
  obtain ⟨S,hS⟩ := shifted_continuous dom zero_lt_one (sub_pos.mpr hb.2) hb.1 le_rfl
    (show b + (0+(T-b)) ≤ T by rw [zero_add,add_sub_cancel])
  simp only [zero_add] at hS
  have hu := q.point_response hY hφ hne hb hB hoff S hS
  have hz := hZ.unique hu zero_lt_one hT
  obtain ⟨δ,hδ,hd⟩ := tail_modulus S q.value F he
  obtain ⟨ρ,hρ,hr⟩ := q.point_modulus hY hφ hb hB hδ
  refine ⟨ρ,hρ,?_⟩
  intro D hD hd' hdiff
  obtain ⟨w⟩ := point_track dom hY hφ l hb X F hD
  have hoff' (k) (t) (ht : b ≤ t) : D k t = 0 := by
    have hh := hd' k t
    rw [hoff _ _ ht,abs_zero] at hh
    exact abs_nonpos_iff.mp hh
  rw [hz]
  exact ⟨_,w.point_response hY hφ hne hb hD hoff' S hS,
    hd w.value (hr w hD hd' hdiff)⟩

end SingleControl.ClearanceBridge.Vary.Common
