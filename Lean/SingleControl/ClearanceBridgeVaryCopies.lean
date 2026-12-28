module
public import SingleControl.ClearanceBridgeVaryBack
public import SingleControl.ClearanceBridgeCyclesPhysical

/-! # Physical realizations with a separate, continuous control parameter -/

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

/-- A smooth family with common compact support and all time derivatives
continuous in both the parameter and time. -/
structure SignalsOn (a b : ℝ) (B : A → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (B i)
  common : ∃ J, IsCompact J ∧ J ⊆ Ioo a b ∧ ∀ i, tsupport (B i) ⊆ J
  joint : ∀ k, Continuous (fun q : A × ℝ => iteratedDeriv k (B q.1) q.2)

def TakesAt (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (a b : ℝ) {A : Type} [TopologicalSpace A] (w : A → ℝ) (e : ℝ)
    {K : Type} [TopologicalSpace K] (i : C(K,A)) (F : C(K,Drive Ω T))
    (X Z : C(K,Scalar Ω)) :=
  ∃ B : A → ℝ → ℝ, SignalsOn a b B ∧ (∀ y, Piece a b (w y) e (B y)) ∧
    ∀ k, Acts dom c Y φ a b (F k) (B (i k)) (recover dom (X k)) (Z k)

def CopiesAt (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    {A : Type} [TopologicalSpace A] (G : A → RunLeg Ω) (w : A → ℝ) (e : ℝ) : Prop :=
  ∀ {T a d : ℝ}, 0 ≤ a → 0 < d → a+d ≤ T →
    ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (i : C(K,A)) (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)),
      ∃ Z : C(K,Scalar Ω), (∀ k, G (i k) a d (F k) (X k) (Z k)) ∧
        Z ∈ closure {W | TakesAt dom c Y φ a (a+d) w e i F X W}

variable {G : A → RunLeg Ω} {mass : A → ℝ} {u : C(K,A)}

theorem CopiesAt.advance (h : CopiesAt dom c Y φ G mass e)
    (ha : 0 ≤ a) (hd : 0 < d) (ht : a+d ≤ T)
    {A B : Set C(K,Scalar Ω)} (hx : X ∈ closure A)
    (step : ∀ x ∈ A, ∀ z, TakesAt dom c Y φ a (a+d) mass e u F x z → z ∈ B) :
    ∃ Z : C(K,Scalar Ω), (∀ k, G (u k) a d (F k) (X k) (Z k)) ∧ Z ∈ closure B := by
  obtain ⟨us,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hx
  let S := insert X (range us)
  let inst : CompactSpace S := isCompact_iff_compactSpace.mp hlim.isCompact_insert_range
  let q : S := ⟨X,mem_insert _ _⟩
  let i (n) : S := ⟨us n,mem_insert_of_mem _ (mem_range_self n)⟩
  have hi : Tendsto i atTop (𝓝 q) := tendsto_subtype_rng.mpr hlim
  let U : C(S × K,Scalar Ω) := ⟨fun x => x.1.val x.2,
    continuous_eval.comp (continuous_fst.subtype_val.prodMk continuous_snd)⟩
  let f : C(S × K,Drive Ω T) := ⟨fun x => F x.2,F.continuous.comp continuous_snd⟩
  obtain ⟨V,hV,hV'⟩ := h (K := S × K) ha hd ht ⟨fun k => u k.2,u.continuous.comp continuous_snd⟩ U f
  refine ⟨V.curry q,fun k => hV (q,k),?_⟩
  refine isClosed_closure.mem_of_tendsto (V.curry.continuous.continuousAt.tendsto.comp hi)
    (.of_forall fun n => ?_)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨W,⟨α,hα,hh,hw⟩,hW⟩ := Metric.mem_closure_iff.mp hV' ε hε
  refine ⟨W.curry (i n),step (us n) (hu n) _ ⟨α,hα,hh,fun k => hw (i n,k)⟩,?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le dist_nonneg).mpr ?_) hW
  exact fun k => ContinuousMap.dist_apply_le_dist (i n,k)
omit [T2Space K] in
theorem copies_margins (hd : 0 < d) (V : C(Margin d × K,Scalar Ω))
    (hi : ∀ k, G (u k) a d (F k) (X k) (V (startMargin hd,k)))
    (hc : ∀ r : Margin d, 0 < r.val → ∀ ε > 0, ∃ Z,
      TakesAt dom c Y φ a (a+d) mass e u F X Z ∧ ∀ k, ‖Z k-V (r,k)‖ < ε) :
    ∃ Z : C(K,Scalar Ω), (∀ k, G (u k) a d (F k) (X k) (Z k)) ∧
      Z ∈ closure {W | TakesAt dom c Y φ a (a+d) mass e u F X W} := by
  refine ⟨V.curry (startMargin hd),hi,Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (V.curry.continuous.continuousAt (x := startMargin hd)) _ (half_pos hε)
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hδ (by linarith : 0 < d/4))
  let r : Margin d := ⟨x,hx.le,(lt_min_iff.mp hx').2.le⟩
  have hd' : dist r (startMargin hd) < δ := by
    change dist x (0:ℝ) < δ
    rw [Real.dist_eq,sub_zero,abs_of_pos hx]
    exact (lt_min_iff.mp hx').1
  obtain ⟨Z,hZ,h'⟩ := hc r hx _ (half_pos hε)
  refine ⟨Z,hZ,?_⟩
  have hh : dist Z (V.curry r) ≤ ε/2 := (ContinuousMap.dist_le (half_pos hε).le).mpr
    (fun k => by rw [dist_eq_norm]; exact (h' k).le)
  rw [dist_comm]
  exact (dist_triangle _ (V.curry r) _).trans_lt ((add_lt_add_of_le_of_lt hh
    (h hd')).trans_eq (add_halves _))

end SingleControl.ClearanceBridge.Vary
