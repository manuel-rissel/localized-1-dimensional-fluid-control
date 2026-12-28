module
public import SingleControl.MarginPiece

/-! # Negative passage with a free margin on both sides -/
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

variable {f : C(K,Drive Ω d)}

theorem realize_pull (h : ConeRealization dom p Y φ)
    (hY : ProfileLift p Y) (hφ : SingleControl.Inlet.Trace c φ)
    (ha : 0 ≤ a) (hd : 0 < d) (hσ : 0 < σ) (hε : 0 < ε)
    (hf : ∀ k, ⇑(f k) =ᵐ[time d] fun t => F k (a+t))
    {r : Margin d} (hr : 0 < r.val)
    (hZ : ∀ k, Reads dom Y (recover dom (X k)) (f k) (padded Profiles.ρ (-σ) d r)
      (0 : Signals c d) (Z k)) :
    ∃ W, Takes dom c Y φ a (a+d) (-σ) (σ+σ) F X W ∧ ∀ k, ‖W k-Z k‖ < ε := by
  have hα := density_pull.control (-σ) hd hr
  have hn (t : ℝ) : padded Profiles.ρ (-σ) d r t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) (span_pos hd r).le)
      (Profiles.ρ_nonneg _)
  obtain ⟨B,hB⟩ := h.negative hφ hd hσ hε ((recover dom).comp X) f hα hn
  exact piece_of_realizes (g := (0 : Signals c d)) hB hY hφ ha hd hf
    (density_pull.pad_mass _ hd r) (fun t ht =>
      (density_pull.pad_bound _ hd r t ht).trans_eq ((abs_neg σ).trans (abs_of_pos hσ))) hZ

end SingleControl.Reversal
