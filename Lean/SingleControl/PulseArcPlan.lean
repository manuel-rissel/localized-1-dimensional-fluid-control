module
public import SingleControl.PulseRestartCommon
public import SingleControl.PulseNormal
public import SingleControl.PulseBackgroundCells
public import Boundary.VelocityLady

/-! # The data of a pulse train in arclength coordinates -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart.Arc
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.ImpulseGeneral.ExtensionBounds (jet jet_path)
open Planar.WallData (Wall)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {c : Wall dom}
  {T b d M B δ : ℝ} {q : ℝ → ℝ} {f : Frame c.L} {tube : Tube f A E δ}
  {s : Switched.Stream} {v : H1 (interior A)}

variable {ι : Type} {m : ℕ} {p : ι × Fin m → Slot} {h : ℝ}

/-- No change to the map on the surviving set is made when one common
bound is used for all the estimates. -/
def widen {r : ℝ} (u : PartialMotion A M h r) (hm : M ≤ B) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    PartialMotion A B h r where
  S := u.S
  F := u.F
  step := { u.step with small := fun x hx =>
    (u.step.small x hx).trans (mul_le_mul_of_nonneg_right hm hh) }
  injective := u.injective
  thin := fun x hx => (u.thin x hx).trans (mul_le_mul_of_nonneg_right hm hh)
  scale := u.scale.imp_left fun he => he.trans (mul_le_mul_of_nonneg_right hm hr)

/-- A cell partition and the two independent physical signals in each slot.
The dummy waveform in the time record is zero. The actual signals below
have no integral constraint. -/
structure Plan (A : Set Plane) (L T b M d h : ℝ) (p : ι × Fin m → Slot) where
  cell : Cells T h p
  last : ∀ j, (cell.J j).stop ≤ b
  radius : ∀ i, (p i).r ≤ M*h
  space : ∀ i, (cell.J i.1).stop - h + d*h ≤ (p i).stop
  apart : ∀ i j, i ≠ j → d*h ≤ |(p i).stop - (p j).stop|
  timing : ∀ i, (p i).bound = 0
  motion : ∀ i, PartialMotion A M h (p i).r
  normal : ι × Fin m → ℝ → ℝ
  scalar : ι × Fin m → ℝ → ℝ → ℝ
  signal : ∀ i, ContDiff ℝ ∞ (normal i)
  support : ∀ i, Function.support (normal i) ⊆ (p i).window
  smooth : ∀ i, ContDiff ℝ ∞ (Function.uncurry (scalar i))
  periodic : ∀ i t, Function.Periodic (scalar i t) L
  inside : ∀ i, tsupport (scalar i) ⊆ (p i).window
  amplitude : ∀ i, ∀ t ∈ Flux.times (p i).stop (p i).r, |normal i t| ≤ M / (p i).r
  height : ∀ i, ∀ t ∈ Flux.times (p i).stop (p i).r, ∀ x, |scalar i t x| ≤ M / (p i).r

variable {L : ℝ}

theorem Plan.before (u : Plan A L T b M d h p) (ht : b < T) (i : ι × Fin m) :
    (p i).stop < T :=
  ((u.cell.inside i).2.trans (u.last _)).trans_lt ht

theorem Plan.after (u : Plan A L T b M d h p) (i : ι × Fin m) :
    d*h ≤ (p i).stop := by
  have he : 0 ≤ (u.cell.J i.1).stop - h :=
    (u.cell.subset i.1 (left_mem_Icc.mpr (sub_le_self _ u.cell.step.le))).1
  exact (le_add_of_nonneg_left he).trans (u.space i)

end SingleControl.PulseRestart.Arc
