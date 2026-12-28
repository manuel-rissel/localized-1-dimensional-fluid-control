module
public import SingleControl.SignedModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Forward and backward operators on the fluid surviving each cut -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Separate
variable {L R θ : ℝ} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {a₀ : Aligned f c θ} {B : Inlet.Band p t} {ho : IsOpen U}
  {hi : U ⊆ Ioo B.low B.high}


variable {m : Cut.OutwardLift p Y} {I : Set ℝ} {ℓ ℓ' : ℝ}
  {A A' : List (Action (a₀.standard B ho hi) f Ω)}
  {P : List (Probe I × ℝ)}


/-- The global flow F is invertible. Its transport operator is restricted
to the initial particles in D, with zero incoming data. -/
structure Transports (u : Cut.Passage Ω) (F : Plane → Plane) (D : Set Plane) : Prop where
  cont : Continuous F
  left : Function.LeftInverse u.back F
  right : Function.RightInverse u.back F
  survives : ∀ x, F x ∈ u.active ↔ x ∈ D
  inside : u.active ⊆ Ω

variable {F G : Plane → Plane}

theorem Transports.comp (hu : Transports u F C) (hv : Transports v G D) :
    Transports (chain u v) (G ∘ F) (C ∩ F ⁻¹' D) := by
  refine ⟨hv.cont.comp hu.cont,hv.left.comp hu.left,hv.right.comp hu.right,?_,
    fun _ hx => hv.inside hx.1⟩
  intro x
  change G (F x) ∈ v.active ∧ v.back (G (F x)) ∈ u.active ↔ x ∈ C ∧ F x ∈ D
  rw [hv.left,hu.survives,hv.survives,and_comm]

theorem Transports.input (h : Transports u F C) : C ⊆ Ω := by
  intro x hx
  exact h.left x ▸ u.stays ((h.survives x).mpr hx)

theorem Transports.active (h : Transports u F C) : u.active = u.back ⁻¹' C := by
  ext x
  simpa only [mem_preimage,h.right x] using h.survives (u.back x)

theorem Transports.image (h : Transports u F C) : F '' C = u.active := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hx => (h.survives _).mpr hx) ?_
  exact fun x hx => ⟨u.back x,by rwa [h.active] at hx,h.right x⟩

theorem Transports.area (h : Transports u F C) : MeasurePreserving F volume volume := by
  refine ⟨h.cont.measurable,?_⟩
  calc
    volume.map F = (volume.map u.back).map F := by rw [u.area.map_eq]
    _ = volume.map (F ∘ u.back) := Measure.map_map h.cont.measurable u.area.measurable
    _ = volume := by rw [show F ∘ u.back = id from funext h.right,Measure.map_id]

theorem Transports.meas (h : Transports u F C) : MeasurableSet C := by
  have he : C = F ⁻¹' u.active := Set.ext fun x => (h.survives x).symm
  rw [he]
  exact h.cont.measurable u.meas

theorem forward_waves_continuous (A : List (Action w f Ω)) :
    Continuous (forward_waves A) := by
  induction A with
  | nil => exact continuous_id
  | cons a A ih =>
    exact ih.comp (a.flow.joint.continuous.comp (continuous_const.prodMk continuous_id))

theorem advance_continuous (dom : Domain Ω Γ) (p : Densities c) (P : List (Probe I × ℝ)) :
    Continuous (advance dom p P) := by
  induction P with
  | nil => exact continuous_id
  | cons k P ih =>
    obtain ⟨k,t⟩ := k
    exact (motion dom p k).joint.continuous.comp (continuous_const.prodMk ih)

end SingleControl.Signed
