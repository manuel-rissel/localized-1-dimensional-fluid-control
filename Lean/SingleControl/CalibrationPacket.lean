module
public import SingleControl.CalibrationQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Physical packet data and measured arclength moments -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {θ : ℝ} {p : Preparation b} {g : Geometry q δ B} {v : Field}

variable {κ k M : ℝ} {H V : ℝ → ℝ}

open SingleControl.Pulse.Cartesian
open LocalizedBoundary.Spatial (Plane)
variable {A E S : Set Plane} {F : Plane → Plane} {f : Frame L} {ξ : Plane → ℝ}

variable {Y : Plane → Plane} {W : Flow}

/-- The coefficient bound B also bounds the wall data and the geometry.
The fixed parameter K controls the positive half-line preparation cells. -/
structure Packet (f : Frame L) (A E : Set Plane) (δ : ℝ) (Y : Plane → Plane)
    (p : Preparation b) (B K θ ℓ ρ e : ℝ) (u : ι → ℝ) (a : ι → ℝ → ℝ) (W : Flow) : Prop where
  tube : Tube f A E δ
  smooth : ContDiff ℝ ∞ Y
  geom : ∀ s, ∀ d ∈ Icc 0 (2*δ), f.total Y s d ≤ B
  windows : Windows L ℓ B (f.flux Y) u a
  boundary : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B
  data : ∀ s, ∀ t ∈ Icc (0:ℝ) 1, |wall a s*b t| ≤ B
  decay : Decay p B K
  nn : 0 ≤ K
  angle : θ ∈ Ioc (0:ℝ) 1
  fine : ℓ < δ
  width : ℓ ≤ θ^2
  radius : ρ = θ^6*ℓ
  passive : ClassicalFlow A Y b e ρ W
  trace : BoundaryData f W (wall a) b e ρ

def moment (f : Frame L) (S : Set Plane) (F : Plane → Plane) (W : Flow)
    (δ e s : ℝ) := ∫ d in Ioo (0:ℝ) δ, f.J s d * projected f S F s d * W e (f.chart s d)

def tested (f : Frame L) (S : Set Plane) (F : Plane → Plane) (W : Flow)
    (δ e : ℝ) (ξ : Plane → ℝ) (s : ℝ) :=
  ∫ d in Ioo (0:ℝ) δ, f.J s d * (pull S F ξ (f.chart s d) * W e (f.chart s d))

namespace Packet

variable (P : Packet f A E δ Y p B K θ ℓ ρ e u a W)
include P

theorem pos : 0 < ρ := by
  have ht := P.angle.1
  have hℓ := P.windows.width
  rw [P.radius]
  positivity

theorem small : ρ ≤ ℓ := P.radius.trans_le
  (mul_le_of_le_one_left P.windows.width.le (pow_le_one₀ P.angle.1.le P.angle.2))

theorem slot :
    PassiveSlot (f.geometry P.smooth P.geom) (f.pull W) b (wall a) L e ρ :=
  P.tube.slot P.passive P.trace P.pos P.windows.nn P.data P.smooth P.geom

theorem column (s : ℝ) :
    Column θ (columnConstant B K) (actual (f.pull W) e ρ δ s) (p.model a u 1 s) :=
  P.decay.column P.windows P.nn P.tube.depth P.fine.le
    (P.small.trans (P.fine.le.trans P.tube.small)) P.width P.angle P.radius P.boundary P.slot s

theorem at_end : ContinuousOn (W e) A :=
  P.passive.cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,hx⟩)

theorem column_measured {G : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry G)) :
    Measurable fun s =>
      ∫ d in Ioo (0:ℝ) δ, G s d * W e (f.chart s d) := by
  classical
  let w := A.piecewise (W e) 0
  have hw : Measurable w :=
    P.at_end.measurable_piecewise continuous_zero.continuousOn P.tube.compact.measurableSet
  have hc := (hg.mul (hw.comp f.cmap.measurable)).stronglyMeasurable
  have hm := (hc.integral_prod_right' (ν := volume.restrict (Ioo (0:ℝ) δ))).measurable
  convert hm using 1
  funext s
  refine setIntegral_congr_fun measurableSet_Ioo fun d hd => ?_
  have hx : f.map (s,d) ∈ A :=
    P.tube.chart_mem s ⟨hd.1.le,hd.2.le.trans (by linarith [P.tube.depth])⟩
  change f.chart s d ∈ A at hx
  simp [w,hx,Frame.map]

theorem moment_measured (m : Moves A S F ℓ M) : Measurable (moment f S F W δ e) := by
  have hc : Continuous (Function.uncurry f.J) := by unfold Function.uncurry Frame.J; fun_prop
  have hg : Measurable (Function.uncurry (projected f S F)) := by
    let g := fun y : Plane => -dot (F (f.map y)-f.point y.1) (f.n y.1)
    have hu : Measurable g := by unfold g dot; have := m.map; have := f.cmap.measurable; fun_prop
    convert hu.indicator (f.cmap.measurable m.region) using 1
    ext y
    simp only [Function.uncurry,projected,pull]
    by_cases hy : f.map y ∈ S
    · exact (indicator_of_mem hy _).trans
        (indicator_of_mem (show y ∈ f.map ⁻¹' S from hy) g).symm
    exact (indicator_of_notMem hy _).trans
      (indicator_of_notMem (show y ∉ f.map ⁻¹' S from hy) g).symm
  exact P.column_measured (G := fun s d => f.J s d * projected f S F s d)
    (hc.measurable.mul hg)

end Packet

end SingleControl.Calibration
