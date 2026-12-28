module
public import SingleControl.MarginLimit
import Mathlib.Tactic.Linarith

/-! # Recovering the prescribed nonzero mass of one physical leg -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable {g : Signals c d} {f : C(K,Drive Ω d)} {B : Unit → ℝ → ℝ}

theorem piece_of_realizes (h : JointWall.Realizes dom Y φ ((recover dom).comp X) f
    (fun _ : Unit => α) (ContinuousMap.const Unit g) B σ ε)
    (hY : ProfileLift p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (ha : 0 ≤ a) (hd : 0 < d)
    (hf : ∀ k, ⇑(f k) =ᵐ[time d] fun t => F k (a+t))
    (hα : Pulse.primitive α d = w) (hc : ∀ t ∈ Icc 0 d, |Pulse.primitive α t| ≤ σ)
    (hZ : ∀ k, Reads dom Y (recover dom (X k)) (f k) α g (Z k)) :
    ∃ W, Takes dom c Y φ a (a+d) w (σ+σ) F X W ∧ ∀ k, ‖W k-Z k‖ < ε := by
  obtain ⟨⟨J,hB⟩,h₁,h₂,h₃⟩ := h
  obtain ⟨D,hD,W,hW⟩ := actual_response dom hY hφ hd hB ((recover dom).comp X) f F hf
  have he : Piece 0 d w (σ+σ) (B ()) := by
    have hb := hB.valid ()
    refine ⟨hb.smooth,hb.compact,by simpa only [sub_self] using hb.support,
      (h₁ ()).trans hα,?_⟩
    intro t ht
    have hh := (abs_add_le _ _).trans (add_le_add (h₂ () t).le (hc t ht))
    rwa [sub_add_cancel] at hh
  refine ⟨⟨fun k => W (k,()),W.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    ⟨_,he.shift ha hd,fun k => (hW k ()).2⟩,?_⟩
  exact fun k => h₃ k () _ (hD ()) _ _ (hW k ()).1 (hZ k)

end SingleControl.Reversal
