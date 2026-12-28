module
public import SingleControl.MarginPiece
import Mathlib.Tactic.Ring

/-! # Positive passages using an available additional inlet trace -/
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

variable {f : C(K,Drive Ω d)} {q : ℝ → ℝ} {g : Signals c d}

theorem realize_push (h : JointWall.Available dom c Y φ q)
    (hY : ProfileLift p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (ha : 0 ≤ a) (hd : 0 < d) (hσ : 0 < σ) (hε : 0 < ε)
    (hf : ∀ k, ⇑(f k) =ᵐ[time d] fun t => F k (a+t))
    {r : Margin d} (hr : 0 < r.val)
    (hg : JointTrace c (φ+q) (padded Cone.Transition.ψ σ d r) g)
    (hZ : ∀ k, Reads dom Y (recover dom (X k)) (f k) (padded Cone.Transition.ψ σ d r)
      g (Z k)) :
    ∃ W, Takes dom c Y φ a (a+d) σ (σ+σ) F X W ∧ ∀ k, ‖W k-Z k‖ < ε := by
  have hα := one_background (density_push.control σ hd hr)
  obtain ⟨B,hB⟩ := h d σ ε hd hσ hε K Unit ((recover dom).comp X) f _ _ _ _
    hα hα (ContinuousMap.const Unit g) (fun _ => by
      filter_upwards [hg] with t ht
      filter_upwards [ht] with y hy
      simpa only [ContinuousMap.const_apply,Pi.add_apply,mul_add] using hy)
  exact piece_of_realizes hB hY hφ ha hd hf
    (density_push.pad_mass _ hd r) (fun t ht =>
      (density_push.pad_bound _ hd r t ht).trans_eq (abs_of_pos hσ)) hZ

end SingleControl.Reversal
