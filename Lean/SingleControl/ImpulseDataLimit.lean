module
public import SingleControl.ImpulseDataUniform

/-! # Pulse convergence from the two cell identities -/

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
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}

open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)
variable {Z : Correction J T}
variable {η : Type} [Fintype η]
variable {b : ℝ} {x : H (interior A)} {g : Lp (H (interior A)) 2 (time T)}
variable {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}
variable {tube : Tube f A E δ}
  {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {J₀ : E₀ →ₗ[ℝ] H (interior A)} {z : Lp E₀ 2 (time T)} {d₀ : Correction J T}

variable {Y₀ : E₀} {a₀ : Lp ℝ 2 (time T)}

def Physical.data (a : Physical tube r η b x J₀ Y₀ a₀ z g d₀ Z) :
    Data tube r η b x J₀ (combined Y₀ a₀ z) g d₀ Z where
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
  coord := a.coord
  regular := a.regular
  total n := multiplier (r n) (a.cell n) a.acts a.normal a.values (a.coord_ae n)
  size := ImpulseData.cap m B a.cap Y₀ a.e
  positive := cap_nonneg m (r 0).bg.positive a.nonneg Y₀ a.e
  uniform := a.uniform
  strong := a.strong_coord
  start := a.start
  force := a.force
  forcing := a.forcing
  background := a.background
  approx := a.approx
  equation := a.equation
  off := a.off
  quiet := a.quiet
  last n i := ((a.cell n).inside i).2.trans (a.last n i.1)

theorem convergence (a : Physical tube r η b x J₀ Y₀ a₀ z g d₀ Z)
    (hY : ContDiff ℝ ∞ Y) (hB : 0 < B) (hγ : γ ∈ Ioc (0:ℝ) 1)
    (hb : 0 < b) (hT : b < T) :
    ∃ H₀ v, Multiplies T (flow J₀ (combined Y₀ a₀ z)) H₀ ∧ Transported v H₀ ∧
      Convergence l x (load tube dom g (d₀ + Z)) v (fun n => (r n).U T) :=
  pulse_limit a.data hY hB hγ hb hT a.last

end SingleControl.ImpulseData

