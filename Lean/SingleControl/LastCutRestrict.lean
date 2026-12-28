module
public import SingleControl.LastCutFree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restriction of the effective equation across the last free gap -/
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

theorem solve_final (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hν : 0 < ν) (hb : 0 < b) (L δ : ℝ) (l : VelocityInterpolation Ω K)
    (x₀ : Solenoidal Ω) (f : Drive Ω b) :
    ∃ u U, Solution l ν x₀.val (fun t => signal L b δ t • Y) f 0 u U := by
  obtain ⟨M,hm,h⟩ := hY.velocity dom (signal_smooth L b δ).continuous b
  have hz := wallSignal_trace dom (c := c) (T := b) 0
  rw [map_zero] at hz
  exact solve dom hν hb l x₀.property h hm f hz

theorem restrict_final (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hν : 0 < ν) (hδ : 0 < δ) (hb : δ < b)
    (h : Solution l ν x₀.val (fun t => signal L b δ t • Y) f 0 u U) :
    ∃ x : X Ω, Gap ν (b-δ) (⇑f) x₀ (curl Ω x) ∧
      ∀ z, Effective dom ν L b δ Y x (⇑f) l z → U b = curlVelocity dom z := by
  have ha := sub_pos.mpr hb
  have hs := sub_le_self b hδ.le
  have hsup : tsupport (signal L b δ) ⊆ Icc (b-δ) b := by
    simpa only [mul_one] using signal_support L b hδ
  have h₀ : ∀ᵐ t ∂time (b-δ), signal L b δ t • Y = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [zero_before (signal_smooth _ _ _).continuous hsup t ht.2,zero_smul]
  have h₁ : ∀ᵐ t ∂time (b-δ), (0 : Lp (H1 Ω) 2 (time b)) t = 0 :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) (Lp.coeFn_zero _ _ _)
  let x := strongValue Ω (U (b-δ))
  have hx : val Ω x = U (b-δ) :=
    (h.smoothing dom hν le_rfl ha.le hs h₀ h₁).1 _ (right_mem_Ioc.mpr ha)
  obtain ⟨r,hr,_⟩ := h.free_prefix ha.le hs h₀ h₁
  refine ⟨x,⟨r,x,by rw [hr]; exact hx,rfl⟩,?_⟩
  have ht : b-δ+δ ≤ b := (sub_add_cancel _ _).le
  obtain ⟨f',hf'⟩ := shift_Lp ha.le ht f
  have hg' : ⇑(0 : Lp (H1 Ω) 2 (time δ)) =ᵐ[time δ]
      fun t => (0 : Lp (H1 Ω) 2 (time b)) (b-δ+t) :=
    by
      filter_upwards [Lp.coeFn_zero (H1 Ω) 2 (time δ),
        Cone.Rough.shift_ae ha.le ht (Lp.coeFn_zero (H1 Ω) 2 (time b))] with t h₁ h₂
      exact h₁.trans h₂.symm
  obtain ⟨M,_,hz⟩ := hY.velocity dom (α := fun t => signal L b δ (b-δ+t))
    ((signal_smooth _ _ _).continuous.comp (continuous_const.add continuous_id)) δ
  obtain ⟨v,_,hv⟩ := h.shift dom.isOpen ha.le ht hz (EventuallyEq.refl _ _) hf' hg'
  rw [← hx] at hv
  intro z he
  have hend := (he f' hf').2 v _ hv
  rwa [sub_add_cancel] at hend

end SingleControl.Cut
