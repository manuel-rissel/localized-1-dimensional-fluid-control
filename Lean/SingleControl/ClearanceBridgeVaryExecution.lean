module
public import SingleControl.ClearanceBridgeVaryLimit

/-! # Terminal executions with a fixed cut and continuously varying prefix -/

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

open SingleControl.TransportBridge SingleControl.SignedRealization
open SingleControl.ClearanceBridge.Playback (Execution)

variable {I : Law p} {ν L : ℝ} {v : A → Cut.Passage Ω} {l : Cut.Passage Ω}
  {C : A → ℝ → ℝ} {m : Cut.OutwardLift p Y} {u : C(K,A)} {B : K → ℝ → ℝ}

structure Timeline (a b L η : ℝ) (C : A → ℝ → ℝ) : Prop where
  signals : SignalsOn a b C
  valid : ∀ i, Execution a b L η (C i)

theorem Timeline.resize {t : ℝ} (h : Timeline b t L η C)
    (ha : 0 ≤ b) (hab : a ≤ b) (hbt : b ≤ t) (ht : t ≤ T) :
    Timeline a T L η C := by
  obtain ⟨J,hc,hj,hs⟩ := h.signals.common
  exact ⟨⟨h.signals.smooth,⟨J,hc,hj.trans (Ioo_subset_Ioo hab ht),hs⟩,h.signals.joint⟩,
    fun i => ((h.valid i).coast ha hbt ht).earlier hab⟩

theorem Timeline.scale (h : Timeline (ν*a) (ν*T) L η C) (hν : 0 < ν) :
    Timeline a T L η (fun i => amplitude ν (C i)) := by
  obtain ⟨J,hJ,hj,hs⟩ := h.signals.common
  have hc := hJ.image (continuous_id.div_const ν : Continuous (fun t : ℝ => t/ν))
  refine ⟨⟨fun i => ((h.valid i).scale hν).piece.smooth,
    ⟨_,hc,?_,fun i => amplitude_support hν (hs i)⟩,?_⟩,fun i => (h.valid i).scale hν⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨(lt_div_iff₀' hν).mpr (hj ht).1,(div_lt_iff₀' hν).mpr (hj ht).2⟩
  intro n
  have h' := (h.signals.joint n).comp (continuous_fst.prodMk
    (continuous_const.mul continuous_snd) : Continuous (fun r : A × ℝ => (r.1,ν*r.2)))
  apply (continuous_const.mul (continuous_const.mul h') :
    Continuous (fun r : A × ℝ => ν * (ν^n * iteratedDeriv n (C r.1) (ν*r.2)))).congr
  rintro ⟨k,t⟩
  unfold amplitude
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul
    ((h.signals.smooth k).of_le (by simp)) ν]
  rfl

def Execute (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    {A : Type} [TopologicalSpace A] (v : A → Cut.Passage Ω) (L : ℝ) : Prop :=
  ∀ {a d T η ε : ℝ}, 0 < a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
  ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (u : C(K,A)) (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)),
    ∃ r ∈ Ico 0 d, ∃ C, Timeline a (a+r) L η C ∧
      ∃ Z : C(K,Scalar Ω), ∀ k, Acts dom c Y φ a (a+r) (F k) (C (u k))
        (recover dom (X k)) (Z k) ∧ ‖Z k - (v (u k)).operator dom.isOpen (X k)‖ < ε

theorem combine (h : Link dom c Y φ (fun _ => l) v)
    (hk : Short dom c Y φ (l.operator dom.isOpen) L) : Execute dom c Y φ v L := by
  intro a d T η ε ha hd ht hη he K _ _ _ u X F
  obtain ⟨r,hr,α,bα,hα,U,hU⟩ := h T a (d/2) (η/2) (ε/2) ha (half_pos hd)
    (by linarith only [ht,hd]) (half_pos hη) (half_pos he) K u X F
  have har := add_pos_of_pos_of_nonneg ha hr.1
  obtain ⟨s,hs,β,hβ,Z,hZ⟩ := hk har (half_pos hd) (by linarith only [hr.2,ht] : a+r+d/2 ≤ T)
    (half_pos hη) (half_pos he) U F
  have h₁ := le_add_of_nonneg_right (a := a) hr.1
  have h₂ := le_add_of_nonneg_right (a := a+r) hs.1
  have bβ : SignalsOn (a+r) (a+r+s) (fun _ : A => β) :=
    ⟨fun _ => hβ.piece.smooth,⟨_,hβ.piece.compact,hβ.piece.support,fun _ => Subset.refl _⟩,
      fun k => (hβ.piece.smooth.continuous_iteratedDeriv k (by simp)).comp continuous_snd⟩
  refine ⟨r+s,⟨add_nonneg hr.1 hs.1,by linarith only [hr.2,hs.2]⟩,
    (fun i => α i + β),?_,Z,?_⟩
  · rw [← add_assoc]
    exact ⟨bα.join bβ h₁ h₂,fun i =>
      ⟨prepend ((hα i).admissible ha.le) hβ ha.le h₁ h₂,
        a,a+r,le_rfl,h₁,h₂,α i,β,hα i,hβ,rfl⟩⟩
  intro k
  rw [← add_assoc]
  exact ⟨(hU k).1.join (Piece.of_admissible ((hα (u k)).admissible ha.le)) hβ.piece h₁ h₂ (hZ k).1,
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hZ k).2 (hU k).2).trans_eq (add_halves ε))⟩

end SingleControl.ClearanceBridge.Vary
