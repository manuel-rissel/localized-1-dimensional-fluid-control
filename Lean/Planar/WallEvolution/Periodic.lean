module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallEvolution.TimeShifts

/-! # Periodic return, Lemma 4.4 -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

/-- Smoothness and support requirements for an Euler path on the real
line. Its period refers to the actual reconstructed velocity. -/
structure Orbit (dom : Domain Ω Γ) (Y : Motion Ω) (D : Data Ω) (S : ℝ) : Prop where
  source : D ∈ valid dom
  euler : Entire dom Y D
  periodic : Function.Periodic (fun t => state dom (Y.q t)) S
  smooth : ∃ V : ℝ → Plane → Plane, ContDiff ℝ ∞ (Function.uncurry V) ∧
    ∀ t, Velocity dom (Y.q t) (V t)
  vorticity : ∃ g : ℝ → Plane → ℝ, ContDiff ℝ ∞ (Function.uncurry g) ∧
    ∃ A : Set Plane, IsCompact A ∧ A ⊆ Ω ∧
      ∀ t, tsupport (g t) ⊆ A ∧ ⇑(Y.q t).1 =ᵐ[volume.restrict Ω] g t

theorem Orbit.driven (h : Orbit dom Y D S) (t : ℝ) : Driven dom (Y.shift t) D S := by
  obtain ⟨V,hv,hV⟩ := h.smooth
  obtain ⟨g,hg,A,hc,hs,he⟩ := h.vorticity
  have hd : ContDiff ℝ ∞ (fun p : ℝ × Plane => (t+p.1,p.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  exact ⟨h.source,fun s _ => h.euler (t+s),
    ⟨fun s => V (t+s),hv.comp hd,fun s _ => hV (t+s)⟩,
    ⟨fun s => g (t+s),hg.comp hd,A,hc,hs,fun s _ => he (t+s)⟩⟩

/-- Lemma 4.4 for a bounded domain, including nonzero constant forcing.
The only assumed membership conditions are on the initial state and
the force. -/
theorem periodic_return_rule (hy : Orbit dom Y D S) (hS : 0 < S)
    (hc : IsClosed (E : Set (X Ω))) (hr : Returns.Stable (rule dom) E)
    (h₀ : state dom (Y.q 0) ∈ E) (hd : state dom D ∈ E)
    (hab : a < b) (hi : Ioo a b ⊆ Ioo 0 S)
    (hshift : ∀ s ∈ Ioo a b, SteadyDifference Y s) (t : ℝ) : state dom (Y.q t) ∈ E := by
  refine cover_period (p := fun v => v ∈ E) hS hy.periodic hab ?_ h₀ t
  intro u s hu hs
  have h₁ : state dom ((Y.shift u).q 0) ∈ E := by simpa [Motion.shift] using hu
  have h₂ : state dom ((Y.shift u).q S) ∈ E :=
    (show state dom (Y.q u) = state dom ((Y.shift u).q S) from (hy.periodic u).symm) ▸ hu
  have h := hy.driven u
  have he := single_shift (hy.euler.shift u) (preserves h hS hr h₁ h₂ hd) h.rich hc hS
    hy.source hd h₁ h₂ (Ioo_subset_Icc_self (hi hs)) ((hshift s hs).shift u)
  change state dom (Y.q (u+(S-s))) ∈ E at he
  rw [show u+(S-s) = u-s+S by ring] at he
  exact (show state dom (Y.q (u-s+S)) = state dom (Y.q (u-s)) from hy.periodic (u-s)) ▸ he

end Planar.Interior.WallEvolution
