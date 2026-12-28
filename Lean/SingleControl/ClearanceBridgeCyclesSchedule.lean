module
public import SingleControl.ClearanceBridgeCycles

/-! # Realizing complete schedules by concatenations of balanced pairs -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Playback
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable {U : C(K,Scalar Ω)} {ds : List (ℝ × ℝ)}

theorem pair_list (hw : 0 < w) (hg : CopiesLeg dom c Y φ G w e) (hj : CopiesLeg dom c Y φ J (-w) e)
    (he : e+e < η) (ha : 0 ≤ a) (hab : a ≤ b)
    (hv : Valid ds) (ht : Ends b ds ≤ T)
    (hx : U ∈ closure (Paired dom c Y φ a b η F X)) :
    ∃ Z : C(K,Scalar Ω), (∀ k, Played G J (F k) b (U k) ds (Z k)) ∧
      Z ∈ closure (Paired dom c Y φ a (Ends b ds) η F X) := by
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

theorem pairs (hw : 0 < w) (hg : CopiesLeg dom c Y φ G w e) (hj : CopiesLeg dom c Y φ J (-w) e)
    (he : e+e < η) (hη : 0 < η) (ha : 0 ≤ a) (hv : Valid ds) (ht : Ends a ds ≤ T)
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) (hε : 0 < ε) :
    ∃ α, Cycles η a (Ends a ds) α ∧ ∃ W : C(K,Scalar Ω), ∀ k,
      Acts dom c Y φ a (Ends a ds) (F k) α (recover dom (X k)) (W k) ∧
      ∃ z, Played G J (F k) a (X k) ds z ∧ ‖W k - z‖ < ε := by
  have hx : X ∈ Paired dom c Y φ a a η F X :=
    ⟨0,.idle hη a,fun _ _ _ hx => hx⟩
  obtain ⟨Z,hZ,hZ'⟩ := pair_list hw hg hj he ha le_rfl hv ht (subset_closure hx)
  obtain ⟨W,⟨α,hα,hW⟩,hW'⟩ := Metric.mem_closure_iff.mp hZ' ε hε
  refine ⟨α,hα,W,fun k => ⟨hW k,Z k,hZ k,?_⟩⟩
  rw [← dist_eq_norm,dist_comm]
  exact (ContinuousMap.dist_apply_le_dist k).trans_lt hW'

def Prefix (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (S R : Scalar Ω → Scalar Ω) : Prop :=
  ∀ (T a d η ε : ℝ), 0 < a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
    ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
      ∀ (X : C(K,Scalar Ω)) (f : C(K,Drive Ω T)),
        ∃ s ∈ Ico 0 d, ∃ α, Cycles η a (a+s) α ∧
          ∃ Z : C(K,Scalar Ω), ∀ k, Acts dom c Y φ a (a+s) (f k) α
            (recover dom (X k)) (Z k) ∧ ‖S (Z k) - R (X k)‖ < ε


open SingleControl.Chart
variable {H H' C E : Set Plane} {u v : Plane → ℝ}
  {A : Extension.Flow H u} {B : Extension.Flow H' v}
  {G' J' : ℝ → RunLeg Ω} {S : ℝ} {l r : Cut.Passage Ω}

theorem pair_prefix (h : PairReady A B G' J' E)
    (dom : Domain Ω Γ) (hz : B.Z ∈ sources Ω E)
    (he : IsClosed E) (hwall : E ⊆ frontier Ω) (hne : E.Nonempty) (hc : IsCompact C)
    (hp : ∀ t ∈ Icc (0:ℝ) S, ∀ x ∈ C, B.Φ (-t) x ∉ E)
    (hS : 0 < S) (hw : r.active = l.active)
    (hback : EqOn r.back (B.Φ (-S) ∘ l.back) l.active)
    (hstay : MapsTo l.back l.active C)
    (hg : ∀ σ > 0, CopiesLeg dom c Y φ (G' σ) σ (σ+σ))
    (hj : ∀ σ > 0, CopiesLeg dom c Y φ (J' σ) (-σ) (σ+σ)) :
    Prefix dom c Y φ (l.operator dom.isOpen) (r.operator dom.isOpen) := by
  intro T a d η ε ha hd ht hη hε K _ _ _ X F
  have hX := isCompact_range X.continuous
  obtain ⟨N,hN⟩ := hX.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨n,hs,hs',ds,_,hv,hend,hz'⟩ := (h.backward dom hz he hwall hne hc hp hS
    (isCompact_range F.continuous) ha.le (lt_add_of_pos_right _ hd) ht hX
    (half_pos hε) (show 0 < η/4 by linarith) hw hback hstay N).exists
  obtain ⟨α,hα,W,hW⟩ := pairs hs (hg _ hs) (hj _ hs) (by linarith) hη ha.le
    hv (hend.le.trans ht) X F (half_pos hε)
  refine ⟨Ends a ds - a,⟨sub_nonneg.mpr (hv.bounds a),by linarith⟩,α,?_,W,?_⟩
  · rwa [add_sub_cancel]
  intro k
  rw [add_sub_cancel]
  obtain ⟨hact,z,hz₀,hz₁⟩ := hW k
  have hb := (hz' _ (mem_range_self k) _ (hN _ (mem_range_self k))).2 z hz₀
    _ (mem_range_self k)
  rw [id_eq,sub_self,norm_zero,zero_add] at hb
  have hd' : ‖l.operator dom.isOpen (W k) - l.operator dom.isOpen z‖ < ε/2 := by
    rw [← map_sub]
    exact (l.norm_act dom.isOpen _).trans_lt hz₁
  exact ⟨hact,(norm_sub_le_norm_sub_add_norm_sub _ (l.operator dom.isOpen z) _).trans_lt
    ((add_lt_add hd' hb).trans_eq (add_halves ε))⟩

end SingleControl.ClearanceBridge.Playback
