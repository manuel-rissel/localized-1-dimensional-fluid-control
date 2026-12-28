module
public import SingleControl.Theorems.CycleInputs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reading physical vorticity from a common free final interval -/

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

/-- The variational path and its actual solenoidal value at the
beginning of the common free tail. -/
structure Track (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (l : VelocityInterpolation Ω M) (b : ℝ) (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T))
    (B : K → ℝ → ℝ) where
  trace : C(K,Signals c T)
  sample : ∀ k, JointTrace c φ (B k) (trace k)
  state : K → V Ω T
  path : K → ℝ → H Ω
  solves : ∀ k, Cone.Rough.Solution l 1 (X k).val (fun t => B k t • Y)
    (F k) (wallSignal dom c T (trace k)) (state k) (path k)
  value : C(K,Solenoidal Ω)
  reads : ∀ k, path k b = (value k).val

theorem track [CompactSpace K] (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (l : VelocityInterpolation Ω M) (hb : b ∈ Ico 0 T)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) (hB : SignalsOn 0 T B) :
    Nonempty (Track dom c Y φ l b X F B) := by
  have hc : Continuous (fun z : K × ℝ => B z.1 z.2) := by
    simpa only [iteratedDeriv_zero] using hB.joint 0
  obtain ⟨G,hG⟩ := traces hφ hc T
  obtain ⟨R,hR,hy,_⟩ := harmonic_family dom hY hc T
  choose v W hw using fun k => solve dom zero_lt_one (hb.1.trans_lt hb.2)
    l (X k).property (hy k) hR (F k) (wallSignal_trace dom (G k))
  let U (k) : Solenoidal Ω := ⟨W k b,tangent (hw k) ⟨hb.1,hb.2.le⟩⟩
  have hu : Continuous U :=
    (weak_continuous dom hY hc X F G hw ⟨hb.1,hb.2.le⟩).subtype_mk _
  exact ⟨⟨G,hG,v,W,hw,⟨U,hu⟩,fun k => rfl⟩⟩

theorem Track.response (q : Track dom c Y φ l b X F B)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0)
    (hb : b ∈ Ico 0 T) (hB : SignalsOn 0 T B) (hoff : ∀ k t, b ≤ t → B k t = 0)
    (S : C(Data Ω T,Scalar Ω))
    (hS : ∀ p, Gap 1 (T-b) (fun t => p.2 (b+t)) p.1 (S p)) :
    Response dom p φ 1 T X F B (S.comp (q.value.prodMk F)) := by
  obtain ⟨J,hJ,hj,hi⟩ := hB.common
  have hT := hb.1.trans_lt hb.2
  refine Response.unit hY hφ hne hT hB.smooth
    (fun k => hJ.of_isClosed_subset (isClosed_tsupport _) (hi k))
    (fun k => (hi k).trans hj) ?_
  intro k
  have hr : Reads dom Y (X k) (F k) (B k) (q.trace k) (S (q.value k,F k)) :=
    ⟨M,l,q.state k,q.path k,q.solves k,read_tail (q.solves k) hb.1 hb.2
      (idle_trace hb.1 (q.sample k) (hoff k)) (q.reads k) (hS (q.value k,F k))⟩
  have hh := hr.acts (a := 0) (F := ⇑(F k)) (β := B k) hY (hB.smooth k).continuous
    hT (q.sample k) (by simp only [zero_add]; exact EventuallyEq.rfl) (fun _ => by rw [zero_add])
  rw [zero_add] at hh
  exact hh

end SingleControl.ClearanceBridge.Vary.Common
