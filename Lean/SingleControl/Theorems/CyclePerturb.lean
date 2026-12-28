module
public import SingleControl.Theorems.CycleEndpoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smoothing each new seam while retaining the physical accuracy -/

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


variable {u : C(K,A)} {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {Z : C(K,Scalar Ω)}

theorem joint_prior (hB : Prior T a B) (ha : 0 ≤ a) (hC : SignalsOn a T C)
    (u : C(K,A)) : SignalsOn 0 T (fun k => B k + C (u k)) := by
  obtain ⟨J,hj⟩ := hB.background
  obtain ⟨I,hi,hi',hs⟩ := hC.common
  have h₁ := hj.inner
  rw [sub_self] at h₁
  refine ⟨fun k => (hj.valid k).smooth.add (hC.smooth _),
    ⟨J ∪ I,hj.compact.union hi,union_subset h₁ (hi'.trans (Ioo_subset_Ioo_left ha)),fun k =>
      (tsupport_add _ _).trans (union_subset_union (hj.common k) (hs _))⟩,?_⟩
  intro n
  apply ((hj.joint n).add ((hC.joint n).comp
    ((u.continuous.comp continuous_fst).prodMk continuous_snd))).congr
  rintro ⟨k,t⟩
  have hB' : ContDiff ℝ n (B k) := (hj.valid k).smooth.of_le (by simp)
  have hC' : ContDiff ℝ n (C (u k)) := (hC.smooth _).of_le (by simp)
  exact (iteratedDeriv_add (hB'.contDiffAt (x := t)) hC'.contDiffAt).symm

theorem trim_smaller (hB : Prior T a B) (hC : SignalsOn a T C)
    (hm : Mask κ δ χ) (u : C(K,A)) (k : K) (t : ℝ) :
    |(B k + trim χ (C (u k))) t| ≤ |(B k + C (u k)) t| := by
  simp only [Pi.add_apply]
  rcases le_or_gt t a with ht|ht
  · obtain ⟨_,_,hj,hs⟩ := hC.common
    have hz : C (u k) t = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (hj (hs _ h)).1.not_ge ht)
    simp [trim,hz]
  rw [hB.off _ _ ht,zero_add,zero_add]
  exact hm.trim_abs _ _

theorem perturb [CompactSpace A] [CompactSpace K]
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (ha : 0 ≤ a) (ht : a < T) (hL : 0 ≤ L) (hη : 0 < η) (he : 0 < ε)
    (hB : Prior T a B) (u : C(K,A)) (hC : Schedule a T L (η/4) C)
    (hZ : Response dom p φ 1 T X F (fun k => B k + C (u k)) Z) :
    ∃ β, Timeline a T L η β ∧ SmoothPassages a T L η β ∧
      ∃ W : C(K,Scalar Ω), Response dom p φ 1 T X F (fun k => B k + β (u k)) W ∧
        ∀ k, ‖W k-Z k‖ < ε := by
  obtain ⟨ρ,hρ,hr⟩ := response_modulus hY hφ hne (ha.trans_lt ht)
    (joint_prior hB ha hC.signals u) hZ he
  obtain ⟨κ,hκ,hk⟩ := hC.trim ha hη hL
  obtain ⟨δ,hδ,χ,hm,hd⟩ := trim_limit hC.signals ha (ha.trans_lt ht) hκ hρ
  obtain ⟨htime,hpass⟩ := hk δ hδ χ hm
  refine ⟨_,htime,hpass,hr _ (joint_prior hB ha htime.signals u)
    (trim_smaller hB hC.signals hm u) ?_⟩
  intro k
  simpa only [Pi.add_apply,add_sub_add_left_eq_sub] using hd (u k)

end SingleControl.ClearanceBridge.Vary.Common
