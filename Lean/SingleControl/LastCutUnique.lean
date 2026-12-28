module
public import SingleControl.LastCutEquation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unique terminal vorticity in the effective equation -/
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


def Effective (dom : Domain Ω Γ) (ν L b δ : ℝ) (Y : H Ω)
    (x : X Ω) (F : ℝ → H Ω) (l : VelocityInterpolation Ω K)
    (z : Scalar Ω) : Prop :=
  ∀ f : Reset.Drive Ω δ, ⇑f =ᵐ[time δ] (fun t => F (b-δ+t)) →
    let Z := fun t => signal L b δ (b-δ+t) • Y
    (∃ u U, Solution l ν (val Ω x) Z f 0 u U) ∧
    ∀ u U, Solution l ν (val Ω x) Z f 0 u U → U δ = curlVelocity dom z

theorem zero_unique (dom : Domain Ω Γ) (hY : ProfileLift p Y) (hd : c.Aligned d)
    {w : @HarmonicLifts p.gates _ _ d} (j : @TraceLifts p.gates _ _ d w)
    {a T : ℝ} {α : ℝ → ℝ} (hα : Continuous α)
    (s : @ScalarSegment p.gates _ _ d w j ν a T F x α 0)
    (hs : @ScalarSegment.graphBound p.gates _ _ d w j _ _ _ _ _ _ _ s) (hδ : 0 < δ)
    (hν : 0 < ν) (he : a+δ = T) (hf : MemLp F 2 (volume.restrict (Icc a T)))
    (l : VelocityInterpolation Ω K)
    {f : Reset.Drive Ω δ} (hf' : ⇑f =ᵐ[time δ] fun t => F (a+t)) :
    let Z := fun t => α (a+t) • Y
    (∃ u U, Solution l ν (val Ω x) Z f 0 u U) ∧
    ∀ u U, Solution l ν (val Ω x) Z f 0 u U →
      U δ = curlVelocity dom (@ScalarSegment.z p.gates _ _ d w j _ _ _ _ _ _ _ s T) := by
  subst T
  let pa : GatePair := p.gates
  intro Z
  obtain ⟨v,hv⟩ := zero_segment dom hY hd j hα s hs hδ hf l hf'
  obtain ⟨M,hm,hz⟩ := hY.velocity dom (α := fun t => α (a+t))
    (hα.comp (continuous_const.add continuous_id)) δ
  exact ⟨⟨v,_,hv⟩,fun _ _ hu => (hu.unique hv dom hν hz hm).1 (right_mem_Icc.mpr hδ.le)⟩

theorem effective_segment (dom : Domain Ω Γ) (hY : ProfileLift p Y) (hd : c.Aligned d)
    {w : @HarmonicLifts p.gates _ _ d} (j : @TraceLifts p.gates _ _ d w)
    (s : @ScalarSegment p.gates _ _ d w j ν (b-δ*1) b F x (signal L b δ) 0)
    (hs : @ScalarSegment.graphBound p.gates _ _ d w j _ _ _ _ _ _ _ s) (hδ : 0 < δ)
    (hν : 0 < ν) (hb : δ ≤ b) (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (l : VelocityInterpolation Ω K) :
    Effective dom ν L b δ Y x F l (@ScalarSegment.z p.gates _ _ d w j _ _ _ _ _ _ _ s b) := by
  intro f hf'
  have ha : 0 ≤ b-δ*1 := by rw [mul_one]; exact sub_nonneg.mpr hb
  have hh := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left ha))
  have h := zero_unique dom hY hd j (signal_smooth L b δ).continuous s hs hδ hν
    (by rw [mul_one,sub_add_cancel]) hh l (f := f) (by rwa [mul_one])
  simpa only [mul_one] using h

end SingleControl.Cut
