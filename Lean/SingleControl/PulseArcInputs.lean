module
public import SingleControl.PulseArcSeries

/-! # From the physical pulse train to the restart inputs -/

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
variable {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
variable {u : Series c T b M d q h p}

omit [∀ n, Fintype (κ n)] in
theorem Bounds.height (a : Bounds u f s v B)
    (tube : Tube f A E δ) (hc : c.path = f.point) (n : ℕ) (i : κ n × Fin m)
    (t : ℝ) (ht : t ∈ Flux.times (p n i).stop (p n i).r) :
    ∀ x ∈ frontier A, |ExtensionBounds.lift a.ext ((u.plan n).scalar i) t x| ≤ B / (p n i).r := by
  rw [tube.wall,← hc]
  rintro _ ⟨r,rfl⟩
  rw [ExtensionBounds.lift_trace _ ((u.plan n).periodic i)]
  exact ((u.plan n).height i t ht r).trans (div_le_div_of_nonneg_right a.scale (p n i).pos.le)

def Bounds.inputs (a : Bounds u f s v B)
    (tube : Tube f A E δ) (hc : c.path = f.point) (n : ℕ) :
    Inputs dom s v T (gap d) (h n) B (p n) (⇑(u.body n))
      (NormalProfile.amplitude q (u.coefficient n))
      (ExtensionBounds.lift a.ext (u.background n))
      (u.plan n).normal (fun i => ExtensionBounds.lift a.ext ((u.plan n).scalar i)) := by
  have hp := reserve u.separated (u.plan n).cell.step (a.fine n) (u.plan n).radius
    (u.plan n).after ((u.plan n).before u.before) (u.plan n).apart
  exact {
    time_pos := u.positive.trans u.before
    harmonic := a.normal.curl
    field := a.normal.field
    bounded := a.wind
    speed := a.speed n
    bg := a.bg n
    packed := hp.1
    schedule := hp.2
    last := (u.plan n).before u.before
    radius := fun i => ((u.plan n).radius i).trans
      (mul_le_mul_of_nonneg_right a.scale (u.plan n).cell.step.le)
    timing := (u.plan n).timing
    signal := (u.plan n).signal
    support := (u.plan n).support
    trace := fun i => ExtensionBounds.lift_smooth_time a.ext ((u.plan n).smooth i)
    inside := fun i => (ExtensionBounds.lift_support a.ext _).trans ((u.plan n).inside i)
    amplitude := fun i t ht => ((u.plan n).amplitude i t ht).trans
      (div_le_div_of_nonneg_right a.scale (p n i).pos.le)
    height := a.height tube hc n
    motion := fun i => widen ((u.plan n).motion i) a.scale (u.plan n).cell.step.le (p n i).pos.le
    variation := ExtensionBounds.cells_variation a.estimate (u.wall_smooth n)
      (u.wall_period n) (a.bg n) (u.plan n).cell (a.fine n)
      (u.plan n).radius (u.bv n) (u.variation n) a.cost (u.plan n).space }

def Bounds.family (a : Bounds u f s v B) (tube : Tube f A E δ) (hc : c.path = f.point) :
    Family tube dom s v T (gap d) B h p where
  body := u.body
  amplitude := fun n => NormalProfile.amplitude q (u.coefficient n)
  lift := fun n => ExtensionBounds.lift a.ext (u.background n)
  normal := fun n => (u.plan n).normal
  scalar := fun n i => ExtensionBounds.lift a.ext ((u.plan n).scalar i)
  data := a.inputs tube hc
  background := fun n => ExtensionBounds.signal c (u.wall_smooth n) T
  on_wall n := by
    rw [← hc]
    exact ExtensionBounds.signal_trace a.ext (u.wall_smooth n) (u.wall_period n) T
  initial := u.initial

end SingleControl.PulseRestart.Arc
