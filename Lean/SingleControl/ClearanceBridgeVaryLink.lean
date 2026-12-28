module
public import SingleControl.ClearanceBridgeVaryStages

/-! # Terminal links with continuous common controls over a compact parameter -/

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

/-- Only the observation and the field parameter select the control.
The incoming control state and body force can vary independently. -/
def Link (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    {A : Type} [TopologicalSpace A] (l r : A → Cut.Passage Ω) : Prop :=
  ∀ (T a d η ε : ℝ), 0 < a → 0 < d → a+d ≤ T → 0 < η → 0 < ε →
    ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
      ∀ (u : C(K,A)) (X : C(K,Scalar Ω)) (f : C(K,Drive Ω T)),
        ∃ s ∈ Ico 0 d, ∃ B, SignalsOn a (a+s) B ∧ (∀ i, Cycles η a (a+s) (B i)) ∧
          ∃ Z : C(K,Scalar Ω), ∀ k, Acts dom c Y φ a (a+s) (f k) (B (u k))
            (recover dom (X k)) (Z k) ∧
            ‖(l (u k)).operator dom.isOpen (Z k) - (r (u k)).operator dom.isOpen (X k)‖ < ε

variable [CompactSpace A] {S : A → ℝ}

theorem bounds (hs : Continuous S) (hp : ∀ i, 0 < S i) :
    ∃ lo > 0, ∃ hi, lo ≤ hi ∧ ∀ i, S i ∈ Icc lo hi := by
  have hc := (isCompact_range hs).insert (1:ℝ)
  obtain ⟨lo,hlo,hl⟩ := hc.exists_isMinOn (Set.insert_nonempty _ _) continuous_id.continuousOn
  obtain ⟨hi,_,hh⟩ := hc.exists_isMaxOn (Set.insert_nonempty _ _) continuous_id.continuousOn
  refine ⟨lo,?_,hi,hh hlo,fun i => ⟨hl (mem_insert_of_mem _ (mem_range_self i)),
    hh (mem_insert_of_mem _ (mem_range_self i))⟩⟩
  rcases hlo with rfl|⟨i,rfl⟩
  · exact zero_lt_one
  exact hp i

open SingleControl.Chart

variable {H H' E : Set Plane} {v v' : Plane → ℝ}
  {Y₀ : Extension.Flow H v} {Z₀ : Extension.Flow H' v'}
  {G J : ℝ → RunLeg Ω} {l r : A → Cut.Passage Ω}

theorem UniformPair.link (h : UniformPair Y₀ Z₀ G J E)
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
    Link dom c Y φ l r := by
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
  obtain ⟨B,bB,hB,V,hV⟩ := pairs (dom := dom) (c := c) (Y := Y) (φ := φ)
    (G := fun i => G (W i)) (J := fun i => J (W i)) (W := W)
    (e := width hi n + width hi n) (fun i => (hw' i).1) (hg W hW _ hi₀ hw')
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

end SingleControl.ClearanceBridge.Vary
