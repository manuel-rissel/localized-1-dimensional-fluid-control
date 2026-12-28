module
public import SingleControl.WeightedTravel
public import SingleControl.CutWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! # Strong output estimate after the final cut removes the unobserved region -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}
variable {Y Z} {b b' t' q M M' N ρ ρ' B ε η ι : ℝ} {H I : Set Plane}
  {a : Plane → ℝ → Plane} {x y z : Scalar Ω}

open SingleControl.Cut
local notation "μ" => volume.restrict Ω
variable {p w : Cut.Passage Ω} {back : Plane → Plane}

theorem read_through (dom : Domain Ω Γ)
    (hf : ⇑y =ᵐ[μ] f) (hw : w.active = p.active) (hb : EqOn w.back (back ∘ p.back) p.active)
    (hp : MapsTo p.back p.active E) (he : 0 ≤ ε)
    (hx : ∀ᵐ s ∂μ, s ∈ E → |x s - (f ∘ back) s| ≤ ε) :
    ‖p.operator dom.isOpen x - w.operator dom.isOpen y‖ ≤ ε * mass dom.bounded := by
  have hm := (p.area.restrict_preimage dom.isOpen.measurableSet).quasiMeasurePreserving.ae hx
  have h₁ := (ae_restrict_iff' p.meas).mp (hm.filter_mono (ae_mono p.sub))
  apply norm_bound
  change ∀ᵐ s ∂μ, |(p.act dom.isOpen x - w.act dom.isOpen y) s| ≤ ε
  filter_upwards [h₁,p.act_ae dom.isOpen x,w.act_ae dom.isOpen y,w.congr dom.isOpen hf,
    Lp.coeFn_sub (p.act dom.isOpen x) (w.act dom.isOpen y)] with s hs h₂ h₃ h₄ h₅
  rw [h₅,Pi.sub_apply,h₂,h₃,h₄,Cut.Passage.apply,Cut.Passage.apply,hw]
  by_cases h : s ∈ p.active
  · rw [indicator_of_mem h,indicator_of_mem h,Function.comp_apply,Function.comp_apply,hb h]
    exact hs h (hp h)
  · simpa [h] using he

theorem Tracks.through (h : Tracks E x (f ∘ back) B M ε)
    (dom : Domain Ω Γ) (hf : ⇑y =ᵐ[μ] f)
    (hw : w.active = p.active) (hb : EqOn w.back (back ∘ p.back) p.active)
    (hp : MapsTo p.back p.active E) (he : 0 ≤ ε) :
    ‖p.operator dom.isOpen x - w.operator dom.isOpen y‖ ≤ B + ε * mass dom.bounded := by
  obtain ⟨v,hv,_,hi⟩ := h
  have hs := read_through dom hf hw hb hp he hi
  have ht : ‖p.operator dom.isOpen x - p.operator dom.isOpen v‖ ≤ B := by
    rw [← map_sub]
    exact (p.norm_act dom.isOpen _).trans hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht hs)

end SingleControl.Reversal
