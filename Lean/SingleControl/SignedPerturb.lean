module
public import SingleControl.SignedIdentify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An arbitrarily accurate signed source with one available correction -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {M : ℝ} {g : Extension.Flow K ψ}
    {B : Extension.Flow (closure Ω) χ}


def Played (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (B : Extension.Flow (closure Ω) χ) (r : ℝ) :=
  ∀ C : Set Plane, IsCompact C →
    (∀ b ∈ Icc 0 r, ∀ x ∈ C, B.Φ (-b) x ∉ inlet c) →
      ∀ l v : Cut.Passage Ω, v.active = l.active →
        EqOn v.back (B.Φ (-r) ∘ l.back) l.active → MapsTo l.back l.active C →
        Before dom c Y φ (l.operator dom.isOpen) (v.operator dom.isOpen)

theorem baseline (hw : WeightedControl dom p Y p.u) (hl : LocalTraces dom c Y p.u) :
    ∃ f : Switched.Stream, Weighted p p.u f ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ closure Ω, ‖Extension.field f.ψ x‖ ≤ M := by
  obtain ⟨U,_,_,_,h⟩ := hl
  have ha := h 0 contDiff_const (by simp [HasCompactSupport]) (by simp)
  obtain ⟨s,hs,hs'⟩ := exists_between c.pos
  have h₀ : (p.u+0) s ≠ 0 := by simpa using (p.in_pos s ⟨hs,hs'⟩).ne'
  obtain ⟨f,hf,_⟩ := hw 0 ha (by simpa using Inlet.inlet_trace p) ⟨s,h₀⟩
  obtain ⟨M,hM⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (Extension.field_smooth f.smooth).continuous.continuousOn
  exact ⟨f,by simpa using hf,max M 0,le_max_right _ _,fun x hx =>
    (hM x hx).trans (le_max_left _ _)⟩

/-- Run the signed leg for a short positive duration r, increasing
the added trace by the signed factor t/r. The background contributes
at most r times a fixed bound to the rescaled generator. -/
theorem perturb (hw : WeightedControl dom p Y p.u) (hp : Patch dom p Y E)
    {f : Switched.Stream} (hf : Weighted p p.u f)
    (hm : ∀ x ∈ closure Ω, ‖Extension.field f.ψ x‖ ≤ M)
    (hg : g.Z ∈ SingleControl.Chart.sources Ω E) (t : ℝ) (hr : 0 < r) :
    ∃ χ : Plane → ℝ, ∃ B : Extension.Flow (closure Ω) χ,
      B.Z ∈ SingleControl.Chart.sources Ω (inlet c) ∧ Played dom c Y p.u B r ∧
      ∀ x ∈ closure Ω, ‖(-r) • B.Z x - t • g.Z x‖ ≤ r*M := by
  obtain ⟨s,hs,hb,hz⟩ := hg
  obtain ⟨q,hq,htr,hne,he⟩ := hp.2 s.ψ s.smooth hb (t/r)
  obtain ⟨l,hl,B,hB,hplay⟩ := hw q hq htr hne
  refine ⟨_,B,hB,hplay r hr,?_⟩
  intro x hx
  have h := patch_field dom hp hl hf hs hb he B x hx
  rw [neg_smul,← smul_neg,h,hz hx,smul_add,smul_smul,mul_div_cancel₀ _ hr.ne',
    add_sub_cancel_right,norm_smul_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left (hm _ hx) hr.le

end SingleControl.Signed
