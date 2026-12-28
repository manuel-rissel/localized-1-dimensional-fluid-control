module
public import SingleControl.Theorems.PriorJoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common prior families with zero wall vorticity data -/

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


open SingleControl.Reflection.Scaling
variable [CompactSpace K] [T2Space K] {Q : Scalar Ω →L[ℝ] Scalar Ω}

theorem point_compare_zero (h : Short dom c Y 0 Q L) (hY : ProfileLift p Y)
    (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β, Window a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p 0 1 T X F B V ∧
      Response dom p 0 1 T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Q (V k)‖ < ε := by
  have hφ : Inlet.Trace c 0 := ⟨contDiff_const,fun _ _ => rfl⟩
  obtain ⟨b,hab,hb⟩ := exists_between ht
  obtain ⟨W,hW⟩ := hB.initial (dom := dom) hY hφ ha hab hb X F
  have hb' := ha.trans_lt hab
  have hT := hb'.trans hb
  obtain ⟨V,hV,hv⟩ := free_parameters (c := c) (Y := Y) (φ := 0) dom hb' hb W F
  obtain ⟨γ,hγ,δ,hδ,hu⟩ := h.finish hT le_rfl hη he V F
  obtain ⟨t,ht',U,hU⟩ := hv γ hγ δ hδ
  obtain ⟨hbt,hd⟩ := max_lt_iff.mp ht'.1
  have hm := max_lt (hb'.trans hbt) hd
  obtain ⟨β,hβ,Z,hZ⟩ := hu t ⟨hm,ht'.2⟩ U (fun k => (hU k).2)
  have hβ' := hβ.earlier (hab.trans hbt).le
  have hs (k : K) : tsupport (B k) ⊆ Ioo 0 T := by simpa only [sub_self] using (hB.valid k).support
  refine ⟨β,hβ',V,Z,?_,?_,fun k => (hZ k).2⟩
  · intro k G hg
    have hp := add_acts hb'.le hb.le (hW k) (hB.zero hab k) (hV k)
    exact physical_zero (hp.force le_rfl le_rfl hg) hY hφ hT (hB.valid k).smooth
      (hB.valid k).compact (hs k) hg
  intro k G hg
  have hp := add_acts hb'.le hbt.le (hW k) (hB.zero hab k) (hU k).1
  have hz := append_acts (hb'.trans hbt).le ht'.2.le hp (hB.zero (hab.trans hbt) k) hβ (hZ k).1
  exact physical_zero (hz.force le_rfl le_rfl hg) hY hφ hT
    ((hB.valid k).smooth.add hβ'.piece.smooth)
    ((hB.valid k).compact.add hβ'.piece.compact)
    ((tsupport_add _ _).trans (union_subset (hs k)
      (hβ'.piece.support.trans (Ioo_subset_Ioo_left ha)))) hg

theorem point_viscosity_zero (h : Short dom c Y 0 Q L) (hY : ProfileLift p Y)
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β, Window a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p 0 ν T X F B V ∧
      Response dom p 0 ν T X F (fun k => B k + β) Z ∧
      ∀ k, ‖Z k - Q (V k)‖ < ε := by
  have hT := ha.trans_lt ht
  obtain ⟨R,hR⟩ := reduced_drive Ω hν hT
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := point_compare_zero h hY (mul_nonneg hν.le ha)
    (mul_lt_mul_of_pos_left ht hν) hη (div_pos he hν) (ν⁻¹ • X) (R.comp F) (hB.rescale hν)
  refine ⟨amplitude ν β,hβ.scale hν,ν • V,ν • Z,?_,?_,?_⟩
  · simpa only [undo hν] using hV.scale hν hT X F hR
  · simpa only [amplitude_add,undo hν] using hZ.scale hν hT X F hR
  intro k
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,map_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg hν.le]
  exact (lt_div_iff₀' hν).mp (hc k)


end SingleControl.ClearanceBridge.Vary.Common
