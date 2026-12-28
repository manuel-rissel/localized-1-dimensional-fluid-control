module
public import SingleControl.PulseBackgroundVariation
public import SingleControl.PulseBackgroundFrame
public import SingleControl.PulseBackgroundConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform background estimates from the arclength jet -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.AppendixWall (smooth_slice smooth_time wall)
open Planar.WallData (HasTrace read read_ae joint_restrict restrictTo read_derivative joint_read)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {T B l r : ℝ} {β : ℝ → ℝ} {F : ℝ → H Ω}
  {g : Flow}

namespace ExtensionBounds
open Planar.WallData (Wall Extension)
variable {c : Wall dom} {e : Extension c} {K M : ℝ} {f : ℝ → ℝ → ℝ}

/-- A single extension works for every member of the family, with constants
independent of the number of cells. The two cost inequalities are met by
increasing the mesh-independent radius B. -/
theorem ambient (h : Estimate Ω e.apply K)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : ∀ t, Function.Periodic (f t) c.L)
    (hB : 0 ≤ B) (hc : Continuous β) (ha : ∀ t ∈ Icc 0 T, |β t| ≤ B)
    (hF : MemLp F 2 (time T)) (hE : (∫ t in Icc 0 T, ‖F t‖^2) ≤ B)
    (hm : ∀ t ∈ Icc 0 T, ‖jet c hf t‖ ≤ M)
    (h₀ : factor dom * (K*M) ≤ B) (h₁ : factor dom * (‖gradMap‖ * (K*M)) ≤ B) :
    Ambient dom T B β F (lift e f) where
  positive := hB
  control := hc
  amplitude := ha
  force := hF
  energy := hE
  smooth := lift_smooth_time e hf
  height := fun t ht p hi =>
    (mul_le_mul_of_nonneg_left (jet_bounds h hf hp (hm t ht) p hi).1
      (factor_pos dom).le).trans h₀
  slope := fun t ht p hi =>
    (mul_le_mul_of_nonneg_left (jet_bounds h hf hp (hm t ht) p hi).2
      (factor_pos dom).le).trans h₁

theorem variation (h : Estimate Ω e.apply K)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : ∀ t, Function.Periodic (f t) c.L)
    (a : Ambient dom T B β F (lift e f)) (hlr : l ≤ r)
    (hv : BoundedVariationOn (jet c hf) (Icc l r)) :
    (∫ t in Icc l r, ‖a.background.d t‖) ≤
      factor dom * K * (eVariationOn (jet c hf) (Icc l r)).toReal :=
  a.variation_of_bv hlr h.nonneg hv (fun x y _ _ _ => jet_increment h hf hp x y)

/-- On a slot with its preceding gap, use the variation of the C² trace
on the containing cell. No variation bound on the entire time axis enters. -/
theorem slot_estimate (h : Estimate Ω e.apply K)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hp : ∀ t, Function.Periodic (f t) c.L)
    (a : Ambient dom T B β F (lift e f)) {s : Slot} {q : ℝ} (hq : 0 ≤ q)
    (hb : Icc (origin s q) s.stop ⊆ Icc l r)
    (hv : BoundedVariationOn (jet c hf) (Icc l r))
    (hB : factor dom * K * (eVariationOn (jet c hf) (Icc l r)).toReal ≤ B) :
    (∫ t in Icc (origin s q) s.stop, ‖a.background.d t‖) ≤ B :=
  a.slot hq h.nonneg hb hv (fun x y _ _ _ => jet_increment h hf hp x y) hB

theorem fixed_extension (c : Wall dom) :
    ∃ (e : Extension c) (K : ℝ), Estimate Ω e.apply K := by
  obtain ⟨e⟩ := c.extension
  exact ⟨e,estimate dom e.formula⟩

/-- The same arclength coordinate and the same bounded spatial extension
work throughout a family of wall inputs on a fixed tubular frame. -/
theorem registered_extension {A E : Set Plane} {L δ : ℝ} {fr : Frame L}
    (tube : Tube fr A E δ) (dom : Domain (interior A) Γ) :
    ∃ (c : Wall dom) (e : Extension c) (K : ℝ),
      c.L = L ∧ c.path = fr.point ∧ Estimate (interior A) e.apply K := by
  obtain ⟨c,hL,hp⟩ := registered tube dom
  obtain ⟨e,K,hK⟩ := fixed_extension c
  exact ⟨c,e,K,hL,hp,hK⟩

end ExtensionBounds
end SingleControl.ImpulseGeneral
