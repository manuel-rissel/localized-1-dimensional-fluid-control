module
public import SingleControl.Theorems.CycleChain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Common reversal schedules for each harmonic flow and their limits -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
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

/-- Only the observation and the field parameter select the control.
The incoming control state and body force can vary independently. -/
def Route (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    {A : Type} [TopologicalSpace A] (l r : A → Cut.Passage Ω) : Prop :=
  ∀ (T a d η ε : ℝ), 0 < a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
    ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
      ∀ (u : C(K,A)) (X : C(K,Scalar Ω)) (f : C(K,Drive Ω T)),
        ∃ s ∈ Ico 0 d, ∃ B, SignalsOn a (a+s) B ∧ Train η a (a+s) B ∧
          ∃ Z : C(K,Scalar Ω), ∀ k, Acts dom c Y φ a (a+s) (f k) (B (u k))
            (recover dom (X k)) (Z k) ∧
            ‖(l (u k)).operator dom.isOpen (Z k) - (r (u k)).operator dom.isOpen (X k)‖ < ε

section
variable [CompactSpace A] {S : A → ℝ}
open SingleControl.Chart

variable {H H' E : Set Plane} {v v' : Plane → ℝ}
  {Y₀ : Extension.Flow H v} {Z₀ : Extension.Flow H' v'}
  {G J : ℝ → RunLeg Ω} {l r : A → Cut.Passage Ω}

theorem route (h : UniformPair Y₀ Z₀ G J E)
    (dom : Domain Ω Γ) (hz : Z₀.Z ∈ sources Ω E)
    (he : IsClosed E) (hwall : E ⊆ frontier Ω) (hne : E.Nonempty)
    (D : Set (A × Plane)) (hD : IsCompact D)
    (hs : Continuous S) (hS : ∀ i, 0 < S i)
    (hp : ∀ i, ∀ t ∈ Icc (0:ℝ) (S i), ∀ x, (i,x) ∈ D → Z₀.Φ (-t) x ∉ E)
    (hw : ∀ i, (r i).active = (l i).active)
    (hback : ∀ i, EqOn (r i).back (Z₀.Φ (-S i) ∘ (l i).back) (l i).active)
    (hstay : ∀ i, ∀ x ∈ (l i).active, (i,(l i).back x) ∈ D)
    (hg : ∀ W : A → ℝ, Continuous W → ∀ σ > 0, (∀ i, W i ∈ Ioc 0 σ) →
      CopiesAt dom c Y φ (fun i => G (W i)) W (σ+σ))
    (hj : ∀ W : A → ℝ, Continuous W → ∀ σ > 0, (∀ i, W i ∈ Ioc 0 σ) →
      CopiesAt dom c Y φ (fun i => J (W i)) (-W) (σ+σ)) :
    Route dom c Y φ l r := by
  intro T a d η ε ha hd ht hη hε K _ _ _ u X F
  have hX := isCompact_range X.continuous
  obtain ⟨N,hN⟩ := hX.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨lo,hlo,hi,hh,hI⟩ := bounds hs hS
  obtain ⟨n,hn,hi',ds,_,hv,hend,hz'⟩ := (h.backward dom hz he hwall hne D hD hs hp
    hlo hh hI (isCompact_range F.continuous) ha.le (lt_add_of_pos_right _ hd) ht hX
    (half_pos hε) (show 0 < η/4 by linarith) hw hback hstay N).exists
  let W i := width (S i) n
  have hW : Continuous W :=
    (Real.continuous_rpow_const (q := (3:ℝ)⁻¹) (by positivity)).comp
      ((hs.div_const _).div_const _)
  have hw' (i) : W i ∈ Ioc 0 (width hi n) :=
    ⟨width_pos (hS i) hn,width_mono (hS i) (hI i).2⟩
  have hi₀ := width_pos (hlo.trans_le hh) hn
  obtain ⟨B,bB,hB,V,hV⟩ := trains (dom := dom) (c := c) (Y := Y) (φ := φ)
    (G := fun i => G (W i)) (J := fun i => J (W i)) (W := W)
    (e := width hi n + width hi n) hW (fun i => (hw' i).1) (hg W hW _ hi₀ hw')
    (hj W hW _ hi₀ hw') (by linarith) hη ha.le hv (hend.le.trans ht) u X F (half_pos hε)
  refine ⟨Ends a ds - a,⟨sub_nonneg.mpr (hv.bounds a),by linarith⟩,B,?_,?_,V,?_⟩
  · rwa [add_sub_cancel]
  · rwa [add_sub_cancel]
  intro k
  rw [add_sub_cancel]
  obtain ⟨hact,z,hz₀,hz₁⟩ := hV k
  have hb := (hz' (u k) _ (mem_range_self k) _ (hN _ (mem_range_self k))).2 z hz₀
    _ (mem_range_self k)
  rw [id_eq,sub_self,norm_zero,zero_add] at hb
  have hd' : ‖(l (u k)).operator dom.isOpen (V k) - (l (u k)).operator dom.isOpen z‖ < ε/2 := by
    rw [← map_sub]
    exact ((l (u k)).norm_act dom.isOpen _).trans_lt hz₁
  exact ⟨hact,(norm_sub_le_norm_sub_add_norm_sub _ ((l (u k)).operator dom.isOpen z) _).trans_lt
    ((add_lt_add hd' hb).trans_eq (add_halves ε))⟩


end

variable {l v r : A → Cut.Passage Ω}

theorem Route.refl (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (l : A → Cut.Passage Ω) : Route dom c Y φ l l := by
  intro T a d η ε _ hd _ hη he K _ _ _ u X f
  refine ⟨0,⟨le_rfl,hd⟩,0,.idle A _ _,?_,X,fun k =>
    ⟨fun U _ hx => by rwa [add_zero],by simpa using he⟩⟩
  rw [add_zero]
  exact .idle hη _

theorem Route.comp (h : Route dom c Y φ l r) (h' : Route dom c Y φ r v) :
    Route dom c Y φ l v := by
  intro T a d η ε ha hd ht hη he K _ _ _ u X f
  obtain ⟨r,hr,α,bα,hα,Z,hZ⟩ := h' T a (d/2) η (ε/2) ha (half_pos hd)
    (by linarith only [ht,hd]) hη (half_pos he) K u X f
  have har := add_pos_of_pos_of_nonneg ha hr.1
  obtain ⟨s,hs,β,bβ,hβ,V,hV⟩ := h T (a+r) (d/2) η (ε/2) har (half_pos hd)
    (by linarith only [ht,hr.2]) hη (half_pos he) K u Z f
  have hab := le_add_of_nonneg_right (a := a) hr.1
  have hbt := le_add_of_nonneg_right (a := a+r) hs.1
  refine ⟨r+s,⟨add_nonneg hr.1 hs.1,by linarith only [hr.2,hs.2]⟩,α+β,?_,?_,V,?_⟩
  · rw [← add_assoc]
    exact bα.join bβ hab hbt
  · rw [← add_assoc]
    exact hα.append hβ
  intro k
  rw [← add_assoc]
  exact ⟨(hZ k).1.append ((hα.get (u k)).admissible ha.le) ((hβ.get (u k)).admissible har.le)
    hab hbt (hV k).1,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hV k).2 (hZ k).2).trans_eq (add_halves ε))⟩

theorem Route.limit
    (h : ∀ δ > 0, ∃ r, Route dom c Y φ l r ∧ ∀ i, (r i).active = (v i).active ∧
      ∀ x ∈ (r i).active, dist ((r i).back x) ((v i).back x) ≤ δ) :
    Route dom c Y φ l v := by
  intro T a d η ε ha hd ht hη he K _ _ _ u X f
  obtain ⟨δ,hδ,hb⟩ := passage_estimate dom (isCompact_range X.continuous) (half_pos he)
  obtain ⟨q,hq,hq'⟩ := h _ hδ
  obtain ⟨r,hr,α,bα,hα,Z,hZ⟩ := hq T a d η (ε/2) ha hd ht hη (half_pos he) K u X f
  refine ⟨r,hr,α,bα,hα,Z,fun k => ⟨(hZ k).1,?_⟩⟩
  have hk := hq' (u k)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hZ k).2 (hb _ _ hk.1 hk.2 _ (mem_range_self k))).trans_eq (add_halves ε))

end SingleControl.ClearanceBridge.Vary.Common
