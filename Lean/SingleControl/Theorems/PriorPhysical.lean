module
public import SingleControl.Theorems.PriorJoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform reversal schedules after arbitrary pointwise supported priors -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
section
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
variable [CompactSpace K] [T2Space K] {v : A → Cut.Passage Ω}

theorem Realize.point_compare (h : Realize dom c Y φ v L) (hv' : Stable dom v) (u : C(K,A)) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β, Schedule a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ 1 T X F B V ∧
      Response dom p φ 1 T X F (fun k => B k + β (u k)) Z ∧
      ∀ k, ‖Z k - (v (u k)).operator dom.isOpen (V k)‖ < ε := by
  obtain ⟨b,hab,hb⟩ := exists_between ht
  obtain ⟨W,hW⟩ := hB.initial (dom := dom) hY hφ ha hab hb X F
  have hb' := ha.trans_lt hab
  have hT := hb'.trans hb
  obtain ⟨V,hV,hv⟩ := free_parameters (c := c) (Y := Y) (φ := φ) dom hb' hb W F
  obtain ⟨γ,hγ,δ,hδ,hu⟩ := h.finish hv' u hT le_rfl hη he V F
  obtain ⟨t,ht',U,hU⟩ := hv γ hγ δ hδ
  obtain ⟨hbt,hd⟩ := max_lt_iff.mp ht'.1
  have hm := max_lt (hb'.trans hbt) hd
  obtain ⟨β,hβ,Z,hZ⟩ := hu t ⟨hm,ht'.2⟩ U (fun k => (hU k).2)
  have hβ' := hβ.resize (hb'.trans hbt).le (hab.trans hbt).le ht'.2.le le_rfl
  refine ⟨β,hβ',V,Z,hB.exists_response hY hφ hne hT ?_,
    ?_,fun k => (hZ k).2⟩
  · intro k
    exact add_acts hb'.le hb.le (hW k) (hB.zero hab k) (hV k)
  refine Response.unit hY hφ hne hT
    (fun k => (hB.valid k).smooth.add (hβ'.valid (u k)).piece.smooth)
    (fun k => (hB.valid k).compact.add (hβ'.valid (u k)).piece.compact) ?_ ?_
  · intro k
    refine (tsupport_add _ _).trans (union_subset ?_
      ((hβ'.valid (u k)).piece.support.trans (Ioo_subset_Ioo_left ha)))
    simpa only [sub_self] using (hB.valid k).support
  intro k
  have hp := add_acts hb'.le hbt.le (hW k) (hB.zero hab k) (hU k).1
  exact append_acts (hb'.trans hbt).le ht'.2.le hp (hB.zero (hab.trans hbt) k) (hβ.valid (u k)).toWindow (hZ k).1

variable [CompactSpace A]

theorem Realize.point_smooth (h : Realize dom c Y φ v L) (hv' : Stable dom v)
    (u : C(K,A)) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) (hL : 0 < L)
    (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β, Timeline a T L η β ∧ SmoothPassages a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ 1 T X F B V ∧
      Response dom p φ 1 T X F (fun k => B k + β (u k)) Z ∧
      ∀ k, ‖Z k - (v (u k)).operator dom.isOpen (V k)‖ < ε := by
  obtain ⟨β,hβ,V,Z,hV,hZ,hc⟩ := h.point_compare hv' u hY hφ hne ha ht
    (show 0 < η/4 by positivity) (half_pos he) X F hB
  obtain ⟨γ,hγ,hpass,W,hW,hw⟩ := point_perturb hY hφ hne ha ht hL.le hη (half_pos he) hB u hβ hZ
  refine ⟨γ,hγ,hpass,V,W,hV,hW,fun k => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Z k) _).trans_lt
    ((add_lt_add (hw k) (hc k)).trans_eq (add_halves ε))

theorem Realize.point_smooth_viscosity (h : Realize dom c Y φ v L) (hv' : Stable dom v) (u : C(K,A)) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hL : 0 < L) (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β, Timeline a T L η β ∧ SmoothPassages a T L η β ∧ ∃ V Z : C(K,Scalar Ω),
      Response dom p φ ν T X F B V ∧
      Response dom p φ ν T X F (fun k => B k + β (u k)) Z ∧
      ∀ k, ‖Z k - (v (u k)).operator dom.isOpen (V k)‖ < ε := by
  have hT := ha.trans_lt ht
  obtain ⟨R,hR⟩ := reduced_drive Ω hν hT
  obtain ⟨β,hβ,hpass,V,Z,hV,hZ,hc⟩ := h.point_smooth hv' u hY hφ hne hL (mul_nonneg hν.le ha)
    (mul_lt_mul_of_pos_left ht hν) hη (div_pos he hν) (ν⁻¹ • X) (R.comp F) (hB.rescale hν)
  refine ⟨fun i => amplitude ν (β i),hβ.scale hν,hpass.scale hν,ν • V,ν • Z,?_,?_,?_⟩
  · simpa only [undo hν] using hV.scale hν hT X F hR
  · simpa only [amplitude_add,undo hν] using hZ.scale hν hT X F hR
  intro k
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,map_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg hν.le]
  exact (lt_div_iff₀' hν).mp (hc k)

end

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.TransportBridge SingleControl.SignedRealization
open SingleControl.ClearanceBridge.Playback (Execution)

variable {I : Law p} {ν L : ℝ} {v : A → Cut.Passage Ω} {l : Cut.Passage Ω}
  {C : A → ℝ → ℝ} {m : Cut.OutwardLift p Y} {u : C(K,A)} {B : K → ℝ → ℝ}

variable {P : List (A → Leg dom p Y I)} [CompactSpace A] [T2Space A]

/-- The parameter of the field list may itself depend on the parameter
of the data. The appended family depends on the former alone. -/
theorem point_continuous (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hL : 0 < L) (hf : ∀ g ∈ P, Family g)
    (hs : ∀ i, clear (Cut.initial m.flow (closure Ω) L) (atIndex P i))
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (u : C(K,A)) (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β : A → ℝ → ℝ, Timeline a T L η β ∧ SmoothPassages a T L η β ∧
      (∀ i, (∫ t in a..T, β i t) = -L ∧
        ∀ t ∈ Icc a T, (∫ s in a..t, β i s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K,Scalar Ω),
        Response dom p I.φ ν T X F B V ∧
        Response dom p I.φ ν T X F (fun k => B k + β (u k)) Z ∧
        ∀ k, (⇑(W k) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V k (run (atIndex P (u k)) (m.flow.Φ (-L) x)))) ∧ ‖Z k - W k‖ < ε := by
  obtain ⟨v,hv,hw,hst,h⟩ := train_execute hY m hL hf hs
  obtain ⟨β,hβ,hpass,V,Z,hV,hZ,hc⟩ := Realize.point_smooth_viscosity h hst u hY I.trace I.nonzero hL hν ha ht hη hε X F hB
  exact ⟨β,hβ,hpass,fun i => totals (hβ.valid i).toWindow ha,V,Z,
    ⟨_,hst u V⟩,hV,hZ,fun k =>
      ⟨pull_formula m L _ (hv (u k)) (hw (u k)) _,hc k⟩⟩

/-- A single continuous family of appended signals for every combination
of the field parameter and the independently varying data and earlier
signals. The fields are read backward starting at the last cut. -/
theorem point_strong (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hL : 0 < L) (hf : ∀ g ∈ P, Family g)
    (hs : ∀ i, clear (Cut.initial m.flow (closure Ω) L) (atIndex P i))
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β : A → ℝ → ℝ, Timeline a T L η β ∧ SmoothPassages a T L η β ∧
      (∀ i, (∫ t in a..T, β i t) = -L ∧
        ∀ t ∈ Icc a T, (∫ s in a..t, β i s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K × A,Scalar Ω),
        (∀ k i G, ⇑(F k) =ᵐ[time T] G →
          Ends p I.φ ν T (X k).val G (B k) (reconstruction dom.curl_bijective (V (k,i))) ∧
          Ends p I.φ ν T (X k).val G (B k + β i) (reconstruction dom.curl_bijective (Z (k,i)))) ∧
        ∀ k i, (⇑(W (k,i)) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V (k,i) (run (atIndex P i) (m.flow.Φ (-L) x)))) ∧ ‖Z (k,i) - W (k,i)‖ < ε := by
  have hB' : PriorFamily T a (fun k : K × A => B k.1) := by
    exact ⟨⟨fun k => hB.valid k.1,
      hB.joint.comp (continuous_fst.fst.prodMk continuous_snd)⟩,
      fun k => hB.off k.1⟩
  obtain ⟨β,hβ,hpass,hint,V,Z,W,hV,hZ,hw⟩ := point_continuous hY m hL hf hs hν ha ht hη hε
    (⟨Prod.snd,continuous_snd⟩ : C(K × A,A))
    ⟨fun k => X k.1,X.continuous.comp continuous_fst⟩
    ⟨fun k => F k.1,F.continuous.comp continuous_fst⟩ hB'
  exact ⟨β,hβ,hpass,hint,V,Z,W,fun k i G hG => ⟨hV (k,i) G hG,hZ (k,i) G hG⟩,
    fun k i => hw (k,i)⟩

end

section
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.TransportBridge SingleControl.SignedRealization
open SingleControl.ClearanceBridge.Playback (Execution)

variable {I : Law p} {ν L : ℝ} {v : A → Cut.Passage Ω} {l : Cut.Passage Ω}
  {C : A → ℝ → ℝ} {m : Cut.OutwardLift p Y} {u : C(K,A)} {B : K → ℝ → ℝ}

variable {P : List (A → Leg dom p Y I)} [CompactSpace A] [T2Space A]

/-- The physical inequalities and continuous choice hold in the
smooth scalar topology, even for arbitrary choices of extensions of
individual legs beyond the wall. -/
theorem point_selectors (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hL : 0 < L) (hf : ∀ g ∈ P, ScalarFamily g)
    (hs : ∀ i, clear (Cut.initial m.flow (closure Ω) L) (atIndex P i))
    (hν : 0 < ν) (ha : 0 ≤ a) (ht : a < T) (hη : 0 < η) (hε : 0 < ε)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PriorFamily T a B) :
    ∃ β : A → ℝ → ℝ, Timeline a T L η β ∧ SmoothPassages a T L η β ∧
      (∀ i, (∫ t in a..T, β i t) = -L ∧
        ∀ t ∈ Icc a T, (∫ s in a..t, β i s) ∈ Icc (-L-η) η) ∧
      ∃ V Z W : C(K × A,Scalar Ω),
        (∀ k i G, ⇑(F k) =ᵐ[time T] G →
          Ends p I.φ ν T (X k).val G (B k) (reconstruction dom.curl_bijective (V (k,i))) ∧
          Ends p I.φ ν T (X k).val G (B k + β i) (reconstruction dom.curl_bijective (Z (k,i)))) ∧
        ∀ k i, (⇑(W (k,i)) =ᵐ[volume.restrict Ω] (m.flow.Φ L '' Cut.initial m.flow Ω L).indicator
          (fun x => V (k,i) (run (atIndex P i) (m.flow.Φ (-L) x)))) ∧ ‖Z (k,i) - W (k,i)‖ < ε :=
  point_strong hY m hL (fun g hg => (hf g hg).family) hs hν ha ht hη hε X F hB

end

end SingleControl.ClearanceBridge.Vary.Common
