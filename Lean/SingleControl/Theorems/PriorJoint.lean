module
public import SingleControl.Theorems.PriorEndpoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full preceding signal in every endpoint comparison -/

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

theorem point_joint (hB : PriorFamily T a B) (ha : 0 ≤ a) (hC : SignalsOn a T C)
    (u : C(K,A)) : PointControls T (fun k => B k + C (u k)) := by
  obtain ⟨I,hi,hi',hs⟩ := hC.common
  have hc : Continuous (fun z : A × ℝ => C z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using hC.joint 0
  refine ⟨fun k => ?_,hB.joint.add
    (hc.comp ((u.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  have hp := hB.valid k
  refine ⟨hp.smooth.add (hC.smooth _),hp.compact.add
    (hi.of_isClosed_subset (isClosed_tsupport _) (hs _)),?_⟩
  refine (tsupport_add _ _).trans (union_subset hp.support ?_)
  rw [sub_self]
  exact (hs _).trans (hi'.trans (Ioo_subset_Ioo_left ha))

theorem point_free (hB : PriorFamily T a B) (ha : 0 ≤ a) (ht : a < T)
    (hC : SignalsOn a T C) (u : C(K,A)) :
    ∃ b ∈ Ico 0 T, ∀ k t, b ≤ t → (B k + C (u k)) t = 0 := by
  obtain ⟨I,hi,hi',hs⟩ := hC.common
  obtain ⟨b,hb,ho⟩ := background_free (ha.trans_lt ht)
    (background hC.smooth hi (hi'.trans (Ioo_subset_Ioo_left ha)) hs hC.joint)
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  refine ⟨max b r,⟨hb.1.trans (le_max_left _ _),max_lt hb.2 hr'⟩,fun k t h => ?_⟩
  rw [Pi.add_apply,hB.zero hr _ _ ((le_max_right _ _).trans h),
    ho _ _ ((le_max_left _ _).trans h),zero_add]

theorem point_smaller (hB : PriorFamily T a B) (hC : SignalsOn a T C)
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

theorem point_perturb [CompactSpace A] [CompactSpace K]
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (ha : 0 ≤ a) (ht : a < T) (hL : 0 ≤ L) (hη : 0 < η) (he : 0 < ε)
    (hB : PriorFamily T a B) (u : C(K,A)) (hC : Schedule a T L (η/4) C)
    (hZ : Response dom p φ 1 T X F (fun k => B k + C (u k)) Z) :
    ∃ β, Timeline a T L η β ∧ SmoothPassages a T L η β ∧
      ∃ W : C(K,Scalar Ω), Response dom p φ 1 T X F (fun k => B k + β (u k)) W ∧
        ∀ k, ‖W k-Z k‖ < ε := by
  obtain ⟨ρ,hρ,hr⟩ := point_response_modulus hY hφ hne (ha.trans_lt ht)
    (point_free hB ha ht hC.signals u) (point_joint hB ha hC.signals u) hZ he
  obtain ⟨κ,hκ,hk⟩ := hC.trim ha hη hL
  obtain ⟨δ,hδ,χ,hm,hd⟩ := trim_limit hC.signals ha (ha.trans_lt ht) hκ hρ
  obtain ⟨htime,hpass⟩ := hk δ hδ χ hm
  refine ⟨_,htime,hpass,hr _ (point_joint hB ha htime.signals u)
    (point_smaller hB hC.signals hm u) ?_⟩
  intro k
  simpa only [Pi.add_apply,add_sub_add_left_eq_sub] using hd (u k)

end SingleControl.ClearanceBridge.Vary.Common
