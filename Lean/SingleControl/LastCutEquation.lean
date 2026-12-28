module
public import SingleControl.LastCutNormal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The effective one-profile equation of the terminal passage -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω


open Planar.ArcControl SingleControl.Cone.Rough
open scoped InnerProductSpace
variable {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {Y : H Ω} {K : ℝ}


theorem empty_trace (c : Arcs Ω Γ) : WallGreen c 0 0 0 := by
  intro i ψ _ _
  have he : (∫ x in Ω, (0 : Scalar Ω) x * fderiv ℝ ψ x (axis i)
      + (0 : H Ω) x i * ψ x) = ∫ _ in Ω, (0:ℝ) := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 μ,Lp.coeFn_zero Vec 2 μ] with x hx hy
    rw [hx,hy]
    simp
  have he' : (∫ y in Planar.ArcControl.region c,
      ψ (c.ξ y) * c.n y i * (0 : BoundaryData c) y) = ∫ _ in Planar.ArcControl.region c, (0:ℝ) := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (Cone.Inlet.ds c)] with y hy
    rw [hy]
    simp
  rw [he,he',integral_zero,integral_zero]

theorem zero_segment (dom : Domain Ω Γ) (hY : ProfileLift p Y) (hd : c.Aligned d)
    {w : @HarmonicLifts p.gates _ _ d} (j : @TraceLifts p.gates _ _ d w)
    {a : ℝ} {α : ℝ → ℝ} (hα : Continuous α)
    (s : @ScalarSegment p.gates _ _ d w j ν a (a+δ) F x α 0)
    (hs : @ScalarSegment.graphBound p.gates _ _ d w j _ _ _ _ _ _ _ s) (hδ : 0 < δ)
    (hf : MemLp F 2 (volume.restrict (Icc a (a+δ))))
    (l : VelocityInterpolation Ω K)
    {f : Reset.Drive Ω δ} (hf' : ⇑f =ᵐ[time δ] fun t => F (a+t)) :
    ∃ u : V Ω δ, Solution l ν (val Ω x) (fun t => α (a+t) • Y) f 0 u
      (fun t => curlVelocity dom (@ScalarSegment.z p.gates _ _ d w j _ _ _ _ _ _ _ s (a+t))) := by
  let pa : GatePair := p.gates
  have he : j.velocity.first.val 0 = Y := same_lift dom hY hd j
  have hu : (fun t => liftBackground j α 0 (a+t)) = fun t => α (a+t) • Y := by
    funext t
    rw [liftBackground,he,Pi.zero_apply,zero_smul,add_zero]
  obtain ⟨M,_,hz⟩ := hY.velocity dom (hα.comp (continuous_const.add continuous_id)) δ
    (α := fun t => α (a+t))
  rw [← hu] at hz
  have hg : ∀ᵐ r ∂time δ, WallGreen c ((0:ℝ) • j.scalar.value)
      ((0:ℝ) • liftGradient j) ((0 : Signals c δ) r) := by
    filter_upwards [Lp.coeFn_zero (BoundaryData c) 2 (time δ)] with r hr
    rw [hr,Pi.zero_apply,zero_smul,zero_smul]
    exact empty_trace c
  have h := segment_solution s hs dom hδ hα continuous_zero hf hg hz rfl l hf'
  rw [hu,map_zero] at h
  simp only [recovered,totalCurl,Pi.zero_apply,zero_smul,add_zero] at h
  exact h

end SingleControl.Cut
