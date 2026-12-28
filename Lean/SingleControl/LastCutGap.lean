module
public import SingleControl.LastCutRestrict

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The last cut after a free gap on a common final time interval -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


open Planar.ArcControl SingleControl.Cone.Rough
open scoped InnerProductSpace
variable {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {Y : H Ω} {K : ℝ}


open SingleControl.Reset
variable {f : Drive Ω b} {P : Set (Data Ω b)} {x₀ : Solenoidal Ω}
    {l : VelocityInterpolation Ω K} {u : V Ω b} {U : ℝ → H Ω}

variable {m : OutwardLift p Y} {dom : Domain Ω Γ}

/-- A compact family of data at the start of the preceding free
gap. All endpoints are read at b, with the same force on the whole
interval. The last δ units of the gap are occupied by the negative
normal pulse with zero effective wall trace. -/
theorem realizes.free_gap (h : realizes m dom) (hY : ProfileLift p Y)
    (hν : 0 < ν) (hL : 0 < L) (hb : 0 < b) (hc : IsCompact P) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < b ∧
      ∀ r ∈ P, ∀ K, ∀ l : VelocityInterpolation Ω K,
        (∃ u U, Solution l ν r.1.val (fun t => signal L b δ t • Y) r.2 0 u U) ∧
        ∀ u U, Solution l ν r.1.val (fun t => signal L b δ t • Y) r.2 0 u U →
          ∀ q, Gap ν b (⇑r.2) r.1 q → ∃ z,
            U b = curlVelocity dom z ∧
            ‖z - (last m.flow dom.isOpen L hL.le).operator dom.isOpen q‖ < ε := by
  obtain ⟨Z,hZ⟩ := initial_continuous dom hν hb le_rfl
  have h₁ := h ν L b hν hL hb (Z '' P) (hc.image Z.continuous)
    (Prod.snd '' P) (hc.image continuous_snd) ε he
  have h₂ := free_early dom hν hb (by positivity : 0 < ε/3) hc hZ
  filter_upwards [h₁,h₂] with δ hδ hg
  refine ⟨hδ.1,hδ.2.1,?_⟩
  intro r hr K l
  refine ⟨solve_final dom hY hν hb L δ l r.1 r.2,?_⟩
  intro u U hu q hq
  obtain ⟨x,hx,hx'⟩ := restrict_final dom hY hν hδ.1 hδ.2.1 (x₀ := r.1) hu
  obtain ⟨z,hz,he'⟩ := hδ.2.2 r.2 (mem_image_of_mem Prod.snd hr) x
  have hq' := hq.unique (hZ r) dom hν hb (Lp.memLp _)
  rw [hq']
  exact ⟨z,hx' z (hz K l),he' _ (mem_image_of_mem Z hr) (hg r hr _ hx).le⟩

end SingleControl.Cut
