module
public import SingleControl.PassiveTraceUnique
import Mathlib.Tactic.Linarith

/-! A difference of wall loads depends only on the prescribed boundary values. -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Passive
open SingleControl.AppendixWall (smooth_slice smooth_time smooth_space)
open Planar.WallData (read read_ae)
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {Y : Plane → Plane} {M : Scalar Ω →L[ℝ] H Ω}
  {V₀ : H Ω} {s : Slot} {u g : Flow} {α : ℝ → ℝ} {T t : ℝ}
local notation "μ" => volume.restrict Ω
open Pulse.Cylinder (clock phase)
open SingleControl.ImpulseGeneral (unitSignal Source)
open SingleControl.Calibration (signedDrift)
open SingleControl.AppendixWall (wallPair wall trace_pair)
variable {A E : Set Plane} {δ C e : ℝ} {f : Frame e}
open SingleControl.Pulse.Cartesian.SlotEnergy (Wind)
variable {dom : Domain (interior A) Γ} {V : H (interior A)}


theorem difference (dom : Domain Ω Γ) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) {z : Scalar Ω} {W : H Ω} {b : Plane → ℝ}
    (he : EqOn (u t - g t) b (frontier Ω))
    (hb : Planar.WallData.HasTrace dom b z W) :
    TracePair z W (fun w => wallPair (wall dom hu) t w - wallPair (wall dom hg) t w) := by
  have hu' := smooth_slice hu t
  have hg' := smooth_slice hg t
  have hh : ContDiff ℝ ∞ (u t + (-1:ℝ) • g t) := hu'.add (contDiff_const.smul hg')
  have he' : EqOn (u t + (-1:ℝ) • g t) b (frontier Ω) := by
    simpa only [neg_smul,one_smul,← sub_eq_add_neg] using he
  have h := (Planar.WallData.trace_iff dom hh he' z W).mp hb
  obtain ⟨h₁,h₂⟩ := AppendixWall.read_sum dom hu' hg' (-1)
  rw [h₁,h₂,neg_smul,one_smul,neg_smul,one_smul,← sub_eq_add_neg,← sub_eq_add_neg,
    sub_sub_eq_add_sub,sub_sub_eq_add_sub] at h
  have hv : DirichletGraph (z+(wall dom hg).g t-(wall dom hu).g t)
      (W+(wall dom hg).grad t-(wall dom hu).grad t) := h
  intro w
  have hp := trace_pair dom hv w
  simp only [wallPair,map_add,inner_add_right] at hp ⊢
  linarith

theorem zero_trace (dom : Domain Ω Γ) :
    Planar.WallData.HasTrace dom 0 0 0 := by
  refine ⟨0,contDiff_const,fun _ _ => rfl,?_⟩
  have h₁ : read dom (continuous_const (y := (0:ℝ))) = 0 := by
    apply Lp.ext
    exact (read_ae dom _).trans (Lp.coeFn_zero ℝ 2 μ).symm
  have h₂ : read dom (smooth_gradient (q := (0:Plane → ℝ)) contDiff_const).continuous = 0 := by
    apply Lp.ext
    filter_upwards [read_ae dom (smooth_gradient (q := (0:Plane → ℝ)) contDiff_const).continuous,
      Lp.coeFn_zero Vec 2 μ] with x hx he
    rw [hx,he]
    simp [Spatial.gradient]
  rw [h₁,h₂,sub_zero,sub_zero]
  exact Planar.WallData.zero_dirichlet

end SingleControl.PassiveTrace
