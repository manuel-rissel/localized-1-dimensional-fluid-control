module
public import SingleControl.PulseArcInputs

/-! # The two moments of the prescribed slots -/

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
open SingleControl.AppendixWall (Correction)
variable {a : Bounds u f s v B} {hc : c.path = f.point}
  {η : Type} [Fintype η] {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {J₀ : E₀ →ₗ[ℝ] H (interior A)} {Y₀ : E₀} {z : Lp E₀ 2 (time T)} {Z : Correction c.L T}

/-- Add the passive packet from the physical slot, pushed by the
prescribed partial motion. The active vorticity is absent here. -/
def incoming (a : Bounds u f s v B) (tube : Tube f A E δ) (hc : c.path = f.point)
    (n : ℕ) (i : κ n × Fin m) : Scalar (interior A) :=
  ((u.plan n).motion i).operator (((a.family tube hc).passive n i).Q (p n i).stop)

/-- These are the displacement expansion, the two cell identities with
their errors and the limiting drift and trace. -/
structure Moments (a : Bounds u f s v B) (tube : Tube f A E δ) (hc : c.path = f.point)
    (η : Type) [Fintype η] (J₀ : E₀ →ₗ[ℝ] H (interior A)) (Y₀ : E₀)
    (z : Lp E₀ 2 (time T)) (Z : Correction c.L T) where
  fields : Fields (interior A) η
  weight : ∀ n, η → κ n × Fin m → ℝ
  cap : ℝ
  nonneg : 0 ≤ cap
  bound : ∀ n j i, |weight n j i| ≤ cap
  shift : Expansion A h fields weight
    (fun n i => ((u.plan n).motion i).S) (fun n i => ((u.plan n).motion i).F)
  wall : ∀ n, κ n → Calibration.Wall c.L
  trace : ℕ → Correction c.L T
  step : ∀ n, StepWall (u.plan n).cell (wall n) (trace n)
  packet : Incoming f A h wall (incoming a tube hc)
  weak : ∀ H : Correction c.L T →L[ℝ] ℝ,
    Tendsto (fun n => H (trace n)) atTop (𝓝 (H Z))
  regular : Regular J₀
  normal : J₀ Y₀ = v.val 0
  e : η → E₀
  values : ∀ j, ⇑(J₀ (e j)) =ᵐ[volume.restrict (interior A)] fun x => vector (fields.value j x)
  velocity : ℕ → Lp E₀ 2 (time T)
  first : ∀ n, ∀ᵐ t ∂time T,
    velocity n t = drift (u.plan n).cell (u.plan n).normal Y₀ e (weight n) t
  strong : Tendsto velocity atTop (𝓝 z)

def Moments.limits (w : Moments a tube hc η J₀ Y₀ z Z) :
    Limits (a.family tube hc) η b u.start J₀ Y₀ (NormalProfile.signal c q u.nr T) z
      u.force (ExtensionBounds.signal c u.wr T) Z where
  scale := u.scale
  cell n := (u.plan n).cell
  fields := w.fields
  weight := w.weight
  cap := w.cap
  nonneg := w.nonneg
  bound := w.bound
  shift := w.shift
  wall := w.wall
  trace := w.trace
  step := w.step
  packet := w.packet
  weak := w.weak
  regular := w.regular
  normal := w.normal
  e := w.e
  values := w.values
  velocity := w.velocity
  first := w.first
  strong := w.strong
  signal n := NormalProfile.signal c q (u.normal_smooth n) T
  sample n := NormalProfile.signal_ae u.periodic (u.normal_smooth n) (u.factorization n) T
  amplitude := NormalProfile.signal_tendsto q u.normal_smooth u.nr u.normal_strong
  curl_limit := u.curl_limit
  forcing := u.forcing
  approx := ExtensionBounds.signal_tendsto u.wall_smooth u.wr u.wall_strong
  off n := NormalProfile.amplitude_off (u.factorization n) (u.off n)
  quiet n := ExtensionBounds.signal_quiet c (u.wall_smooth n) u.positive.le (u.quiet n)
  last n := (u.plan n).last

end SingleControl.PulseRestart.Arc
