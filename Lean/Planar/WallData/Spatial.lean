module

public import Planar.WallData.Stream

/-! # Time-dependent smooth ambient data for both wall traces -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 280000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

/-- Smooth extensions with continuous dependence of just the spatial
derivatives used in the weak equation. Time differentiability is needed
only for the boundary vorticity. -/
structure Data (Q : Type*) [TopologicalSpace Q] where
  a : Q → ℝ → Plane → ℝ
  g : Q → ℝ → Plane → ℝ
  g' : Q → ℝ → Plane → ℝ
  smooth : ∀ q t, ContDiff ℝ ∞ (a q t)
  trace : ∀ q t, ContDiff ℝ ∞ (g q t)
  dtime : ∀ q t x, HasDerivAt (fun r => g q r x) (g' q t x) t
  first : Continuous (fun x : (Q × ℝ) × Plane => fderiv ℝ (a x.1.1 x.1.2) x.2)
  second : Continuous (fun x : (Q × ℝ) × Plane => fderiv ℝ (fderiv ℝ (a x.1.1 x.1.2)) x.2)
  value : Continuous (fun x : (Q × ℝ) × Plane => g x.1.1 x.1.2 x.2)
  space : Continuous (fun x : (Q × ℝ) × Plane => fderiv ℝ (g x.1.1 x.1.2) x.2)
  time : Continuous (fun x : (Q × ℝ) × Plane => g' x.1.1 x.1.2 x.2)

namespace Data
variable (d : Data Q)

theorem lap :
    Continuous (fun x : (Q × ℝ) × Plane => planarLap (d.a x.1.1 x.1.2) x.2) :=
  ((d.second.clm_apply continuous_const).clm_apply continuous_const).add
    ((d.second.clm_apply continuous_const).clm_apply continuous_const)

theorem velocity :
    Continuous (fun x : (Q × ℝ) × Plane => stream (d.a x.1.1 x.1.2) x.2) :=
  turn.continuous.comp (gradMap.continuous.comp d.first)

theorem jet_continuous (dom : Domain Ω Γ) :
    Continuous (fun y : Q × ℝ => jet dom (d.smooth y.1 y.2)) := by
  apply Continuous.subtype_mk
  suffices h : Continuous (fun y : Q × ℝ => fun i : Fin 3 =>
      (jet dom (d.smooth y.1 y.2)).val i) from
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => H Ω)).comp h
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    have hc := joint_read dom (fun y : Q × ℝ => (stream_smooth (d.smooth y.1 y.2)).continuous)
      d.velocity
    exact hc.congr fun y => Lp.ext ((read_ae dom _).trans (jet_value dom (d.smooth y.1 y.2)).symm)
  | succ j =>
    let f (y : Q × ℝ) (x : Plane) := turn (gradMap (fderiv ℝ (fderiv ℝ (d.a y.1 y.2)) x (axis j)))
    have hc : Continuous (fun z : (Q × ℝ) × Plane => f z.1 z.2) :=
      turn.continuous.comp (gradMap.continuous.comp (d.second.clm_apply continuous_const))
    have hf (y : Q × ℝ) : Continuous (f y) := hc.comp (f := fun x : Plane => (y,x)) (continuous_const.prodMk continuous_id)
    exact (joint_read dom hf hc).congr fun y =>
      Lp.ext ((read_ae dom (hf y)).trans (jet_partial dom (d.smooth y.1 y.2) j).symm)

theorem potential_continuous (dom : Domain Ω Γ) :
    Continuous (fun y : Q × ℝ => potential dom (d.smooth y.1 y.2)) :=
  (d.jet_continuous dom).sub ((Fields.tangent_uniform dom).continuous.comp
    (joint_read dom (fun y : Q × ℝ => (lap_smooth (d.smooth y.1 y.2)).continuous) d.lap))

theorem time_slice (q : Q) (t : ℝ) : Continuous (d.g' q t) :=
  d.time.comp (f := fun x : Plane => ((q,t),x)) (continuous_const.prodMk continuous_id)

def wall (dom : Domain Ω Γ) (q : Q) : Trace Ω where
  g t := read dom (d.trace q t).continuous
  grad t := read dom (smooth_gradient (d.trace q t)).continuous
  dt t := sourceMap dom (read dom (d.time_slice q t))

theorem wall_value (dom : Domain Ω Γ) :
    Continuous (fun y : Q × ℝ => (d.wall dom y.1).g y.2) :=
  joint_read dom (fun y : Q × ℝ => (d.trace y.1 y.2).continuous) d.value

theorem wall_grad (dom : Domain Ω Γ) :
    Continuous (fun y : Q × ℝ => (d.wall dom y.1).grad y.2) :=
  joint_read dom (fun y : Q × ℝ => (smooth_gradient (d.trace y.1 y.2)).continuous)
    (gradMap.continuous.comp d.space)

theorem wall_time (dom : Domain Ω Γ) :
    Continuous (fun y : Q × ℝ => (d.wall dom y.1).dt y.2) :=
  (sourceMap dom).continuous.comp (joint_read dom
    (fun y : Q × ℝ => d.time_slice y.1 y.2) d.time)

theorem wall_valid (dom : Domain Ω Γ) (q : Q) (T : ℝ) :
    (d.wall dom q).Valid T := by
  refine ⟨((d.wall_value dom).comp (continuous_const.prodMk continuous_id)).continuousOn,
    ((d.wall_grad dom).comp (continuous_const.prodMk continuous_id)).continuousOn,
    ((d.wall_time dom).comp (continuous_const.prodMk continuous_id)).continuousOn,?_⟩
  have hc := joint_slice (f := d.g') d.time q
  exact lift_derivative dom (joint_read dom (d.time_slice q) hc).continuousOn
    (fun t _ => read_derivative dom (fun r => (d.trace q r).continuous)
      (d.time_slice q) hc (d.dtime q) t)
end Data

end Planar.WallData
