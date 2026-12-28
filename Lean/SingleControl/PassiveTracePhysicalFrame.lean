module
public import SingleControl.PulseBackgroundFrame
public import SingleControl.PulseDirection
import Mathlib.Tactic.Linarith

/-! # Embedding the full arclength chart -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough
open scoped ContDiff Topology InnerProductSpace

variable {A E Γ : Set Plane} {L δ θ T : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ}
  {φ ψ : Plane → ℝ} {u g : Flow}

theorem point_on (tube : Tube f A E δ) (x : ℝ) : f.point x ∈ frontier (interior A) :=
  ImpulseGeneral.ExtensionBounds.wall_point tube x

/-- The inner tubular chart is injective at every positive depth.
Coincident endpoints at depth zero have coincident outward normals,
so moving them into the fluid gives the same injectivity on the wall. -/
theorem point_injective (tube : Tube f A E δ) (dom : Domain (interior A) Γ) :
    InjOn f.point (Ico 0 L) := by
  obtain ⟨w⟩ := WallMotion.exists_motion dom
  exact ImpulseGeneral.ExtensionBounds.frame_inj tube w

theorem point_mod (f : Frame L) (x : ℝ) : f.point (toIcoMod f.length 0 x) = f.point x := by
  have he := f.period.zsmul (toIcoDiv f.length 0 x) (toIcoMod f.length 0 x)
  rw [toIcoMod_add_toIcoDiv_zsmul] at he
  exact he.symm

theorem point_shift (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (θ : ℝ) :
    InjOn (fun x => f.point (θ+x)) (Ico 0 L) := by
  intro x hx y hy he
  have he' : toIcoMod f.length 0 (θ+x) = toIcoMod f.length 0 (θ+y) := by
    refine point_injective tube dom (toIcoMod_mem_Ico' f.length _)
      (toIcoMod_mem_Ico' f.length _) ?_
    rwa [point_mod,point_mod]
  have h : toIcoMod f.length 0 x = toIcoMod f.length 0 y := by
    apply (toIcoMod_eq_toIcoMod f.length).mpr
    simpa only [add_sub_add_left_eq_sub] using (toIcoMod_eq_toIcoMod f.length).mp he'
  rwa [(toIcoMod_eq_self f.length).mpr (show x ∈ Ico 0 (0+L) by simpa using hx),
    (toIcoMod_eq_self f.length).mpr (show y ∈ Ico 0 (0+L) by simpa using hy)] at h

theorem point_translate (f : Frame L) (θ t : ℝ) :
    f.point (θ + toIcoMod f.length 0 (t-θ)) = f.point t := by
  have he := f.period.zsmul (toIcoDiv f.length 0 (t-θ)) (θ + toIcoMod f.length 0 (t-θ))
  rw [add_assoc,toIcoMod_add_toIcoDiv_zsmul,add_sub_cancel] at he
  exact he.symm

end SingleControl.PassiveTrace
