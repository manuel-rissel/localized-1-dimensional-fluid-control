module
public import SingleControl.LastCutMiddle

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compactly supported negative normal controls on a fixed interval -/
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

variable {Q : Set (Scalar Ω)} {D : Set (Drive Ω b)} {ρ θ : ℝ}
    {m : OutwardLift p Y} {dom : Domain Ω Γ}


open SingleControl.Injection

theorem realizes.finish (h : realizes m dom) (hY : ProfileLift p Y)
    (hν : 0 < ν) (hL : 0 < L) (hb : 0 < b) (hc : IsCompact P) (he : 0 < ε)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < b ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < b-s ∧ Control b Δ (signal L (b-s) δ) ∧
        StrongCut dom m ν L hL b (b-s) δ ε P := by
  obtain ⟨Z,hZ⟩ := initial_continuous dom hν hb le_rfl
  let V := last m.flow dom.isOpen L hL.le
  let J := V.operator dom.isOpen
  obtain ⟨ρ,hρ,hcoast⟩ := short_finish dom hν hb ((hc.image Z.continuous).image J.continuous)
    (hc.image continuous_snd) he
  have h₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [hcoast,free_early dom hν hb (half_pos hρ) hc hZ,
    h₀.eventually (gt_mem_nhds (lt_min hb hΔ)),self_mem_nhdsWithin] with s h₁ h₂ hs hpos
  have hs' : 0 < s := hpos
  have ha := sub_pos.mpr (lt_min_iff.mp hs).1
  have hab := sub_lt_self b hs'
  have hΔ' := sub_pos.mpr (lt_min_iff.mp hs).2
  refine ⟨hs',(lt_min_iff.mp hs).1,?_⟩
  have hg := h.free_gap hY hν hL ha (hc.image (initialData_continuous hab.le)) (half_pos hρ)
  filter_upwards [hg,h₀.eventually (gt_mem_nhds hΔ')] with δ hd hd'
  have hl : b-Δ < b-s-δ := by linarith only [show δ < Δ-s from hd']
  refine ⟨hd.1,hd.2.1,signal_control L hd.1 hl hab,?_⟩
  intro r hr K l
  constructor
  · obtain ⟨M,hm,hvel⟩ := hY.velocity dom (signal_smooth L (b-s) δ).continuous b
    have hz := wallSignal_trace dom (c := c) (T := b) 0
    rw [map_zero] at hz
    exact solve dom hν hb l r.1.property hvel hm r.2 hz
  intro u U hu q hq
  have hq' := hq.unique (hZ r) dom hν hb (Lp.memLp _)
  subst q
  have hsc : StrongCut dom m ν L hL (b-s) (b-s) δ (ρ/2) (initialData hab.le '' P) := hd.2.2
  obtain ⟨z,q',hz,hq',he'⟩ := middle_cut hY hν hL ha hab.le hsc r hr hu
  have hin := h₂ r hr q' hq'
  have hu' : ‖J q' - J (Z r)‖ < ρ/2 := by
    rw [← map_sub]
    exact (V.norm_act dom.isOpen _).trans_lt hin
  have hc' : ‖z-J (Z r)‖ < ρ :=
    (norm_sub_le_norm_sub_add_norm_sub z (J q') _).trans_lt
      ((add_lt_add he' hu').trans_eq (add_halves ρ))
  obtain ⟨z',hz',hgap⟩ := cut_coast dom hν hd.1 ha.le hab (x₀ := r.1) hu hz
  rw [sub_sub_cancel] at hgap
  exact ⟨z',hz',h₁ _ (mem_image_of_mem _ (mem_image_of_mem _ hr)) r.2
    (mem_image_of_mem _ hr) z hc' z' hgap⟩

end SingleControl.Cut
