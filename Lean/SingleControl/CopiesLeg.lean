module
public import SingleControl.JointWallNegative
public import SingleControl.TravelBack
import Mathlib.Tactic.Linarith

/-! # Propagation of uniform approximability through a common controlled interval -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

def Takes (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (a b w e : ℝ) {K : Type} [TopologicalSpace K] (F : C(K,Drive Ω T))
    (X Z : C(K,Scalar Ω)) :=
  ∃ α, Piece a b w e α ∧
    ∀ k, Acts dom c Y φ a b (F k) α (recover dom (X k)) (Z k)

def CopiesLeg (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (G : RunLeg Ω) (w e : ℝ) : Prop :=
  ∀ {T a d : ℝ}, 0 ≤ a → 0 < d → a+d ≤ T →
    ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)),
      ∃ Z : C(K,Scalar Ω), (∀ k, G a d (F k) (X k) (Z k)) ∧
        Z ∈ closure {W | Takes dom c Y φ a (a+d) w e F X W}

theorem CopiesLeg.advance (h : CopiesLeg dom c Y φ G w e)
    (ha : 0 ≤ a) (hd : 0 < d) (ht : a+d ≤ T)
    {A B : Set C(K,Scalar Ω)} (hx : X ∈ closure A)
    (step : ∀ x ∈ A, ∀ z, Takes dom c Y φ a (a+d) w e F x z → z ∈ B) :
    ∃ Z : C(K,Scalar Ω), (∀ k, G a d (F k) (X k) (Z k)) ∧ Z ∈ closure B := by
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hx
  let S := insert X (range u)
  let inst : CompactSpace S := isCompact_iff_compactSpace.mp hlim.isCompact_insert_range
  let q : S := ⟨X,mem_insert _ _⟩
  let i (n) : S := ⟨u n,mem_insert_of_mem _ (mem_range_self n)⟩
  have hi : Tendsto i atTop (𝓝 q) := tendsto_subtype_rng.mpr hlim
  let U : C(S × K,Scalar Ω) := ⟨fun x => x.1.val x.2,
    continuous_eval.comp (continuous_fst.subtype_val.prodMk continuous_snd)⟩
  let f : C(S × K,Drive Ω T) := ⟨fun x => F x.2,F.continuous.comp continuous_snd⟩
  obtain ⟨V,hV,hV'⟩ := h ha hd ht U f
  refine ⟨V.curry q,fun k => hV (q,k),?_⟩
  refine isClosed_closure.mem_of_tendsto (V.curry.continuous.continuousAt.tendsto.comp hi)
    (.of_forall fun n => ?_)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨W,⟨α,hα,hw⟩,hW⟩ := Metric.mem_closure_iff.mp hV' ε hε
  refine ⟨W.curry (i n),step (u n) (hu n) _ ⟨α,hα,fun k => hw (i n,k)⟩,?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le dist_nonneg).mpr ?_) hW
  exact fun k => ContinuousMap.dist_apply_le_dist (i n,k)

end SingleControl.Reversal
