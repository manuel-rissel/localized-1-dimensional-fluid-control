module
public import SingleControl.CalibrationAnswer
public import SingleControl.Theorems.CalibrationPacket
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The packet error in the dual of the tangential trace space -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y z : Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

/-- Riesz representative of the full arclength correction, including
outside the prescribed control arc. -/
def fullInsertion (tube : Tube f A E δ) (dom : Domain (interior A) Γ) :
    Wall L →L[ℝ] H1 (interior A) := (trace_exists tube dom).choose.adjoint

theorem fullInsertion_pair (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (e : Wall L) (w : H1 (interior A)) :
    dualInput (interior A) (fullInsertion tube dom e) w =
      ⟪e,(trace_exists tube dom).choose w⟫_ℝ :=
  (trace_exists tube dom).choose.adjoint_inner_left w e

theorem fullInsertion_wall (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (e : Wall L) : dualInput (interior A) (fullInsertion tube dom e) ∈
      Cone.Rough.Wall (interior A) := by
  intro j v hv he hz
  obtain ⟨w⟩ := WallMotion.exists_motion dom
  have h₀ (s : ℝ) : tangential f v s = 0 := by
    have hs : f.point s ∈ frontier (interior A) := by
      rw [tube.wall_interior,tube.wall]
      exact mem_range_self _
    rw [tangential,frame_normal tube w]
    exact hz _ hs w.ψ w.smooth (w.wall _ hs).1
      (norm_ne_zero_iff.mp ((w.normal hs).trans_ne one_ne_zero))
      (Eventually.of_forall w.region)
  have ht : (trace_exists tube dom).choose j = 0 := by
    apply Lp.ext
    refine ((trace_exists tube dom).choose_spec j v hv he).trans ?_
    exact EventuallyEq.trans (Eventually.of_forall h₀) (Lp.coeFn_zero _ _ _).symm
  rw [fullInsertion_pair,ht,inner_zero_right]

theorem fullInsertion_load (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (e : Wall L) (w : X (interior A)) :
    dualInput (interior A) (fullInsertion tube dom e) (tangent (interior A) w) =
      wallLoad tube dom e (curl (interior A) w) := by
  rw [fullInsertion_pair]
  change _ = ⟪e, (trace_exists tube dom).choose
    (tangent (interior A) (reconstruction dom.curl_bijective (curl (interior A) w)))⟫_ℝ
  rw [reconstruction_curl]

theorem fullInsertion_signal (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (e : Wall L) (r : Lp ℝ 2 (time T)) :
    TraceInput (interior A) T (scaled (fullInsertion tube dom e) r) := by
  filter_upwards [scaled_eq (fullInsertion tube dom e) r] with t ht
  rw [ht,map_smul]
  exact (Cone.Rough.Wall (interior A)).smul_mem _ (fullInsertion_wall tube dom e)

private theorem fullInsertion_scaled (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (e : Wall L) (d : ℝ) (w : X (interior A)) :
    1 * ⟪tangent (interior A) w,d • fullInsertion tube dom e⟫_ℝ =
      (d • ((wallLoad tube dom e).comp (curl (interior A)))) w := by
  refine (one_mul _).trans ((dual_eval (d • fullInsertion tube dom e) w).symm.trans ?_)
  rw [map_smul]
  exact congrArg (d * ·) (fullInsertion_load tube dom e w)

theorem fullInsertion_map (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (e : Wall L) (r : Lp ℝ 2 (time T)) :
    wallMap (interior A) T 1 (scaled (fullInsertion tube dom e) r) =
      errorLoad tube dom e r := by
  apply Lp.ext
  filter_upwards [wallMap_ae 1 (scaled (fullInsertion tube dom e) r),
    scaled_eq (fullInsertion tube dom e) r,scaled_eq ((wallLoad tube dom e).comp
      (curl (interior A))) r] with t hm hs he
  apply ContinuousLinearMap.ext
  intro w
  refine (hm w).trans ?_
  refine (congrArg (fun v : H1 (interior A) => 1 * ⟪tangent (interior A) w,v⟫_ℝ) hs).trans ?_
  refine (fullInsertion_scaled tube dom e (r t) w).trans ?_
  exact congrArg (fun p : X (interior A) →L[ℝ] ℝ => p w) he.symm

end SingleControl.Calibration
