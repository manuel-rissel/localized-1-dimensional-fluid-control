module
public import SingleControl.ImpulseSmoothMesh

/-! # Terminal convergence from the smooth background and cell moments -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
variable {A E Γ : Set Plane} {B J K T γ δ : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}

open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)
variable {Z : Correction J T}
variable {η : Type} [Fintype η]
variable {b : ℝ} {g : Lp (H (interior A)) 2 (time T)}
  {g' : ℕ → Lp (H (interior A)) 2 (time T)}
variable {tube : Tube f A E δ}
  {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {J₀ : E₀ →ₗ[ℝ] H (interior A)} {z : Lp E₀ 2 (time T)} {d₀ : Correction J T}

variable {Y₀ : E₀} {a₀ : Lp ℝ 2 (time T)}
variable {ω₀ : Scalar (interior A)} {background : ℕ → Correction J T}
  {s : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (load tube dom (g' n) (background n)) (P n)}

def Mesh.physical (a : Mesh tube g' background s η b ω₀ J₀ Y₀ a₀ z g d₀ Z) :
    Physical tube s η b (recover dom ω₀) J₀ Y₀ a₀ z g d₀ Z where
  scale := a.scale
  cell := a.cell
  fields := a.fields
  weight := a.weight
  cap := a.cap
  nonneg := a.nonneg
  bound := a.bound
  shift := a.shift
  wall := a.wall
  trace := a.trace
  step := a.step
  packet := a.packet
  weak := a.weak
  U := a.U
  acts := a.acts
  regular := a.regular
  normal := a.normal
  e := a.e
  values := a.values
  velocity := a.velocity
  first := a.first
  strong := a.strong
  signal := a.signal
  sample := a.sample
  amplitude := a.amplitude
  start := ImpulseData.initial dom a.curl_limit a.initial
  force := g'
  forcing := a.forcing
  background := background
  approx := trace_limit a.small a.value_error
  equation _ := rfl
  off := a.off
  quiet := a.quiet
  last := a.last

/-- The limiting trace is G + D, the drift is aY + Γ and the initial
velocity is reconstructed from the limiting vorticity. -/
theorem pulse_convergence (a : Mesh tube g' background s η b ω₀ J₀ Y₀ a₀ z g d₀ Z)
    (hY : ContDiff ℝ ∞ Y) (hB : 0 < B) (hγ : γ ∈ Ioc (0:ℝ) 1)
    (hb : 0 < b) (hT : b < T) :
    ∃ H₀ v, Multiplies T (flow J₀ (combined Y₀ a₀ z)) H₀ ∧ Transported v H₀ ∧
      Convergence l (recover dom ω₀) (load tube dom g (d₀ + Z)) v (fun n => (s n).U T) :=
  convergence a.physical hY hB hγ hb hT

end SingleControl.ImpulseData

