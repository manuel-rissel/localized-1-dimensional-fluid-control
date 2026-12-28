module
public import SingleControl.Theorems.CycleEstimate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small changes of the control with a common free interval -/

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


variable [CompactSpace K]
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {Z : C(K,Scalar Ω)}

theorem tail_modulus (S : C(Data Ω T,Scalar Ω)) (U : C(K,Solenoidal Ω))
    (F : C(K,Drive Ω T)) (he : 0 < ε) :
    ∃ δ > 0, ∀ W : C(K,Solenoidal Ω), (∀ k, dist (U k) (W k) < δ) →
      ∀ k, ‖S (W k,F k) - S (U k,F k)‖ < ε := by
  have h := (isCompact_range (U.continuous.prodMk F.continuous)).uniformContinuousAt_of_continuousAt S
    (fun _ _ => S.continuous.continuousAt) (Metric.dist_mem_uniformity he)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_uniformity_dist.mp h
  refine ⟨δ,hδ,fun W hw k => ?_⟩
  have hh : dist (U k,F k) (W k,F k) < δ := by
    rw [Prod.dist_eq,dist_self]
    exact max_lt (hw k) hδ
  rw [← dist_eq_norm,dist_comm]
  exact hd hh (mem_range_self k)

/-- This is a perturbation of a physical solution. We first compare
the actual weak velocities at the start of the free tail, then use
the common free evolution to compare the strong terminal vorticities. -/
theorem response_modulus (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) (hT : 0 < T)
    (hB : SignalsOn 0 T B) (hZ : Response dom p φ 1 T X F B Z) (he : 0 < ε) :
    ∃ ρ > 0, ∀ D : K → ℝ → ℝ, SignalsOn 0 T D →
      (∀ k t, |D k t| ≤ |B k t|) →
      (∀ k, (∫ t, (D k t - B k t)^2 ∂time T) < ρ^2) →
      ∃ W : C(K,Scalar Ω), Response dom p φ 1 T X F D W ∧
        ∀ k, ‖W k - Z k‖ < ε := by
  obtain ⟨J,hJ,hj,hi⟩ := hB.common
  obtain ⟨b,hb,hoff⟩ := background_free hT (background hB.smooth hJ hj hi hB.joint)
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨q⟩ := track dom hY hφ l hb X F hB
  obtain ⟨S,hS⟩ := shifted_continuous dom zero_lt_one (sub_pos.mpr hb.2) hb.1 le_rfl
    (show b + (0+(T-b)) ≤ T by rw [zero_add,add_sub_cancel])
  simp only [zero_add] at hS
  have hu := q.response hY hφ hne hb hB hoff S hS
  have hz := hZ.unique hu zero_lt_one hT
  obtain ⟨δ,hδ,hd⟩ := tail_modulus S q.value F he
  obtain ⟨ρ,hρ,hr⟩ := q.modulus hY hφ hb hB hδ
  refine ⟨ρ,hρ,?_⟩
  intro D hD hd' hdiff
  obtain ⟨w⟩ := track dom hY hφ l hb X F hD
  have hoff' (k) (t) (ht : b ≤ t) : D k t = 0 := by
    have hh := hd' k t
    rw [hoff _ _ ht,abs_zero] at hh
    exact abs_nonpos_iff.mp hh
  rw [hz]
  exact ⟨_,w.response hY hφ hne hb hD hoff' S hS,
    hd w.value (hr w hD hd' hdiff)⟩

end SingleControl.ClearanceBridge.Vary.Common
