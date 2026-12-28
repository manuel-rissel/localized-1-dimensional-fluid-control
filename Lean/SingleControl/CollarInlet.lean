module

public import SingleControl.CollarAlign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Lifting a regular inlet band to periodic speed and profile data
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

namespace Aligned

def physical (a : Aligned f c θ) (p : Densities c) {φ : ℝ → ℝ} (hφ : Inlet.Trace c φ)
    (ho : IsOpen U) (hp : U ⊆ Ioi 0) (hr : ∀ t ∈ U, Inlet.Regular p t) : Wall L U where
  q := fullTrace f θ p.u
  φ := fullTrace f θ φ
  smooth_q := a.smooth _ (Inlet.inlet_trace p)
  smooth_φ := a.smooth _ hφ
  repeat_q := fullTrace_periodic f θ p.u
  repeat_φ := fullTrace_periodic f θ φ
  regular s hs := by
    have hl : label f θ s ∈ Ioo 0 c.L := Inlet.positive_preimage p (hp hs) rfl
    rw [a.deriv_label hl]
    exact hr _ hs _ rfl
  op := ho
  pos := hp

def standard (a : Aligned f c θ) (B : Inlet.Band p t)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) : Wall L U :=
  a.physical p (Inlet.inlet_trace p) ho (fun _ hu => B.positive.trans (hs hu).1)
    (fun _ hu => B.regular _ (hs hu))

variable (a : Aligned f c θ) (B : Inlet.Band p t) (ho : IsOpen U)
  (hs : U ⊆ Ioo B.low B.high)

/-- Actual location of a point on an inverse branch in the global arclength. -/
def branch (θ : ℝ) (B : Inlet.Band p t) (i : Inlet.Fibre p t) (u : ℝ) := θ + B.a i u

theorem interior (i : Inlet.Fibre p t) {u : ℝ} (hu : u ∈ Ioo B.low B.high) :
    B.a i u ∈ Ioo 0 c.L := Inlet.positive_preimage p (B.positive.trans hu.1) (B.right u hu i)

theorem speed (i : Inlet.Fibre p t) (hu : u ∈ U) :
    (a.standard B ho hs).q (branch θ B i u) = u :=
  (a.exact_trace (interior B i (hs hu)) p.u).trans (B.right _ (hs hu) _)

theorem derivative (i : Inlet.Fibre p t) (hu : u ∈ U) :
    deriv (a.standard B ho hs).q (branch θ B i u) = deriv p.u (B.a i u) :=
  a.exact_deriv (interior B i (hs hu)) p.u

theorem weight (i : Inlet.Fibre p t) (hu : u ∈ U) :
    (a.standard B ho hs).weight (branch θ B i u) = B.W i u := by
  change fullTrace f θ p.u (θ+B.a i u) * deriv (fullTrace f θ p.u) (θ+B.a i u) *
    |deriv (fullTrace f θ p.u) (θ+B.a i u)| = _
  rw [a.exact_trace (interior B i (hs hu)),a.exact_deriv (interior B i (hs hu))]
  rfl

theorem location (i : Inlet.Fibre p t) (hu : u ∈ U) (h d : ℝ) :
    (a.standard B ho hs).location h (branch θ B i u) d =
    (u/h,|deriv p.u (B.a i u)| * d/h) := by
  rw [Wall.location,a.speed B ho hs i hu,a.derivative B ho hs i hu]

theorem cover (h : (a.standard B ho hs).q s ∈ U) :
    ∃ i : Inlet.Fibre p t, let u := (a.standard B ho hs).q s
      label f θ s = B.a i u ∧ f.point s = c.ξ (B.a i u) ∧
      (a.standard B ho hs).weight s = B.W i u ∧
      ∀ d, f.chart s d = f.chart (branch θ B i u) d := by
  let u := (a.standard B ho hs).q s
  have hu : p.u (label f θ s) = u := rfl
  obtain ⟨i,hi⟩ := B.cover u (hs h) _ hu
  have hp := B.positive.trans (hs h).1
  have hl : label f θ s ∈ Ioo 0 c.L := Inlet.positive_preimage p hp hu
  refine ⟨i,hi.symm,(a.point_of_positive (p := p) (s := s) hp).trans (congrArg c.ξ hi.symm),?_,?_⟩
  · change fullTrace f θ p.u s * deriv (fullTrace f θ p.u) s *
      |deriv (fullTrace f θ p.u) s| = B.W i u
    rw [a.deriv_label hl,Inlet.Band.W,hi]
    rfl
  intro d
  rw [branch,show B.a i ((a.standard B ho hs).q s) = label f θ s from hi]
  exact (label_chart f θ s d).symm

end Aligned
end SingleControl.CollarWave
