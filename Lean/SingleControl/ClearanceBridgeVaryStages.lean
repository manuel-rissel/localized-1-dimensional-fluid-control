module
public import SingleControl.ClearanceBridgeVaryCopies

/-! # Joining continuous pulse families while preserving every reversal certificate -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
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

theorem SignalsOn.join {B C : A → ℝ → ℝ} (hB : SignalsOn a b B) (hC : SignalsOn b T C)
    (hab : a ≤ b) (hbt : b ≤ T) : SignalsOn a T (B+C) := by
  obtain ⟨J,hJ,hj,hs⟩ := hB.common
  obtain ⟨I,hI,hi,hr⟩ := hC.common
  refine ⟨fun y => (hB.smooth y).add (hC.smooth y),
    ⟨J ∪ I,hJ.union hI,union_subset (hj.trans (Ioo_subset_Ioo_right hbt))
      (hi.trans (Ioo_subset_Ioo_left hab)),fun y =>
        (tsupport_add _ _).trans (union_subset_union (hs _) (hr _))⟩,?_⟩
  intro k
  apply ((hB.joint k).add (hC.joint k)).congr
  rintro ⟨y,s⟩
  have h₁ : ContDiff ℝ k (B y) := (hB.smooth y).of_le (by simp)
  have h₂ : ContDiff ℝ k (C y) := (hC.smooth y).of_le (by simp)
  exact (iteratedDeriv_add (h₁.contDiffAt (x := s)) h₂.contDiffAt).symm

theorem SignalsOn.idle (A : Type) [TopologicalSpace A] (a b : ℝ) :
    SignalsOn a b (0 : A → ℝ → ℝ) :=
  ⟨fun _ => contDiff_const,(silent A zero_lt_one a b).common,(silent A zero_lt_one a b).joint⟩

variable {G J : A → RunLeg Ω} {W : A → ℝ} {u : C(K,A)}

def Stages (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (a b η : ℝ) {K : Type} [TopologicalSpace K] (u : C(K,A)) (F : C(K,Drive Ω T)) (X : C(K,Scalar Ω)) :
    Set C(K,Scalar Ω) :=
  {Z | ∃ α, SignalsOn a b α ∧ (∀ i, Cycles η a b (α i)) ∧
    ∀ k, Acts dom c Y φ a b (F k) (α (u k)) (recover dom (X k)) (Z k)}

variable {r s : ℝ} {U : C(K,Scalar Ω)}
theorem pair_step (hw : ∀ i, 0 < W i) (hg : CopiesAt dom c Y φ G W e) (hj : CopiesAt dom c Y φ J (-W) e)
    (he : e+e < η) (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 < r) (hs : 0 < s)
    (ht : b+r+s ≤ T) (hx : U ∈ closure (Stages dom c Y φ a b η u F X)) :
    ∃ V W : C(K,Scalar Ω), (∀ k, G (u k) b r (F k) (U k) (V k)) ∧
      (∀ k, J (u k) (b+r) s (F k) (V k) (W k)) ∧
      W ∈ closure (Stages dom c Y φ a (b+r+s) η u F X) := by
  let A := Stages dom c Y φ a b η u F X
  let B := {V | ∃ Q ∈ A, TakesAt dom c Y φ b (b+r) W e u F Q V}
  have hb := ha.trans hab
  have hb' : b ≤ b+r := le_add_of_nonneg_right hr.le
  have hb'' : b+r ≤ b+r+s := le_add_of_nonneg_right hs.le
  obtain ⟨V,hV,hV'⟩ := hg.advance (B := B) hb hr (hb''.trans ht) hx
    (fun x h z h' => ⟨x,h,h'⟩)
  have step : ∀ x ∈ B, ∀ z, TakesAt dom c Y φ (b+r) (b+r+s) (-W) e u F x z →
      z ∈ Stages dom c Y φ a (b+r+s) η u F X := by
    rintro x ⟨q,⟨γ,bγ,hγ,hq⟩,α,bα,hα,hx'⟩ z ⟨β,bβ,hβ,hz⟩
    have h (i) : Cycles η b (b+r+s) (α i + β i) :=
      .pair hb (lt_add_of_pos_right _ hr) (lt_add_of_pos_right _ hs) (hw i) he (hα i) (hβ i)
    refine ⟨γ+(α+β),bγ.join (bα.join bβ hb' hb'') hab (hb'.trans hb''),
      fun i => (hγ i).append (h i),?_⟩
    exact fun k => (hq k).append ((hγ (u k)).admissible ha) ((h (u k)).admissible hb)
      hab (hb'.trans hb'') ((hx' k).join (hα _) (hβ _) hb' hb'' (hz k))
  obtain ⟨W,hW,hW'⟩ := hj.advance (hb.trans hb') hs ht hV' step
  exact ⟨V,W,hV,hW,hW'⟩
variable {U : C(K,Scalar Ω)} {ds : List (ℝ × ℝ)}

theorem pair_list (hw : ∀ i, 0 < W i) (hg : CopiesAt dom c Y φ G W e) (hj : CopiesAt dom c Y φ J (-W) e)
    (he : e+e < η) (ha : 0 ≤ a) (hab : a ≤ b)
    (hv : Valid ds) (ht : Ends b ds ≤ T)
    (hx : U ∈ closure (Stages dom c Y φ a b η u F X)) :
    ∃ Z : C(K,Scalar Ω), (∀ k, Played (G (u k)) (J (u k)) (F k) b (U k) ds (Z k)) ∧
      Z ∈ closure (Stages dom c Y φ a (Ends b ds) η u F X) := by
  induction ds generalizing b U with
  | nil => exact ⟨U,fun _ => rfl,hx⟩
  | cons p ds ih =>
    obtain ⟨r,s⟩ := p
    obtain ⟨hr,hs⟩ := hv (r,s) List.mem_cons_self
    have hv' : Valid ds := fun p hp => hv p (List.mem_cons_of_mem _ hp)
    obtain ⟨V,W,hV,hW,hW'⟩ := pair_step hw hg hj he ha hab hr hs
      ((hv'.bounds _).trans ht) hx
    obtain ⟨Z,hZ,hZ'⟩ := ih (hab.trans ((le_add_of_nonneg_right hr.le).trans
      (le_add_of_nonneg_right hs.le))) hv' ht hW'
    exact ⟨Z,fun k => ⟨_,_,hV k,hW k,hZ k⟩,hZ'⟩

theorem pairs (hw : ∀ i, 0 < W i) (hg : CopiesAt dom c Y φ G W e) (hj : CopiesAt dom c Y φ J (-W) e)
    (he : e+e < η) (hη : 0 < η) (ha : 0 ≤ a) (hv : Valid ds) (ht : Ends a ds ≤ T)
    (u : C(K,A)) (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) (hε : 0 < ε) :
    ∃ α, SignalsOn a (Ends a ds) α ∧ (∀ i, Cycles η a (Ends a ds) (α i)) ∧ ∃ W : C(K,Scalar Ω), ∀ k,
      Acts dom c Y φ a (Ends a ds) (F k) (α (u k)) (recover dom (X k)) (W k) ∧
      ∃ z, Played (G (u k)) (J (u k)) (F k) a (X k) ds z ∧ ‖W k - z‖ < ε := by
  have hx : X ∈ Stages dom c Y φ a a η u F X :=
    ⟨0,.idle A a a,fun _ => .idle hη a,fun _ _ _ hx => hx⟩
  obtain ⟨Z,hZ,hZ'⟩ := pair_list hw hg hj he ha le_rfl hv ht (subset_closure hx)
  obtain ⟨W,⟨α,bα,hα,hW⟩,hW'⟩ := Metric.mem_closure_iff.mp hZ' ε hε
  refine ⟨α,bα,hα,W,fun k => ⟨hW k,Z k,hZ k,?_⟩⟩
  rw [← dist_eq_norm,dist_comm]
  exact (ContinuousMap.dist_apply_le_dist k).trans_lt hW'


end SingleControl.ClearanceBridge.Vary
