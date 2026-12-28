module
public import SingleControl.Theorems.PriorData

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variational paths for pointwise compactly supported inputs -/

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


variable {M : ℝ} {l : VelocityInterpolation Ω M}
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)}

theorem point_drift (dom : Domain Ω Γ) (hY : ProfileLift p Y) [CompactSpace K]
    (hB : PointControls T B) :
    ∃ M ≥ 0, ∀ (k : K) (β : ℝ → ℝ), Continuous β → (∀ t, |β t| ≤ |B k t|) →
      Velocity T M (fun t => β t • Y) := by
  obtain ⟨R,hR,hy⟩ := harmonic_bound dom hY
  have hc : Continuous (fun z : K × ℝ => B z.1 z.2) := by
    exact hB.joint
  obtain ⟨M,hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0 * R,mul_nonneg (le_max_right _ _) hR,fun k β hβ hb =>
    ⟨(hβ.smul continuous_const).aestronglyMeasurable,?_⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  filter_upwards [hy,Lp.coeFn_smul (β t) Y] with x hx he
  rw [he,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul ((hb t).trans ((hM (k,t) ⟨mem_univ _,ht⟩).trans (le_max_left _ _)))
    hx (norm_nonneg _) (le_max_right _ _)
theorem point_track [CompactSpace K] (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (l : VelocityInterpolation Ω M) (hb : b ∈ Ico 0 T)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : PointControls T B) :
    Nonempty (Track dom c Y φ l b X F B) := by
  have hc : Continuous (fun z : K × ℝ => B z.1 z.2) := by
    exact hB.joint
  obtain ⟨G,hG⟩ := traces hφ hc T
  obtain ⟨R,hR,hy,_⟩ := harmonic_family dom hY hc T
  choose v W hw using fun k => solve dom zero_lt_one (hb.1.trans_lt hb.2)
    l (X k).property (hy k) hR (F k) (wallSignal_trace dom (G k))
  let U (k) : Solenoidal Ω := ⟨W k b,tangent (hw k) ⟨hb.1,hb.2.le⟩⟩
  have hu : Continuous U :=
    (weak_continuous dom hY hc X F G hw ⟨hb.1,hb.2.le⟩).subtype_mk _
  exact ⟨⟨G,hG,v,W,hw,⟨U,hu⟩,fun k => rfl⟩⟩

theorem Track.point_response (q : Track dom c Y φ l b X F B)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hb : b ∈ Ico 0 T) (hB : PointControls T B) (hoff : ∀ k t, b ≤ t → B k t = 0)
    (S : C(Data Ω T,Scalar Ω))
    (hS : ∀ p, Gap 1 (T-b) (fun t => p.2 (b+t)) p.1 (S p)) :
    Response dom p φ 1 T X F B (S.comp (q.value.prodMk F)) := by
  have hT := hb.1.trans_lt hb.2
  refine Response.unit hY hφ hne hT (fun k => (hB.valid k).smooth)
    (fun k => (hB.valid k).compact)
    (fun k => by simpa only [sub_self] using (hB.valid k).support) ?_
  intro k
  have hr : Reads dom Y (X k) (F k) (B k) (q.trace k) (S (q.value k,F k)) :=
    ⟨M,l,q.state k,q.path k,q.solves k,read_tail (q.solves k) hb.1 hb.2
      (idle_trace hb.1 (q.sample k) (hoff k)) (q.reads k) (hS (q.value k,F k))⟩
  have hh := hr.acts (a := 0) (F := ⇑(F k)) (β := B k) hY ((hB.valid k).smooth).continuous
    hT (q.sample k) (by simp only [zero_add]; exact EventuallyEq.rfl) (fun _ => by rw [zero_add])
  rw [zero_add] at hh
  exact hh

end SingleControl.ClearanceBridge.Vary.Common
