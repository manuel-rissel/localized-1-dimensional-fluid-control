module
public import SingleControl.ImpulseSmooth

/-! # Pulse meshes with varying initial curl and uniform-in-space trace errors -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.AppendixWall (Correction)
open SingleControl.Calibration (Wall)

variable {A E Γ : Set Plane} {B J K T γ δ : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]

/-- It is enough to bound the error in values. In particular the C² norm
of a smooth wall error can be used as the time-dependent majorant. -/
structure Mesh (tube : Tube f A E δ)
    (g' : ℕ → Lp (H (interior A)) 2 (time T)) (background : ℕ → Correction J T)
    (s : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (load tube dom (g' n) (background n)) (P n))
    (η : Type) [Fintype η] (b : ℝ) (ω₀ : Scalar (interior A))
    (J₀ : E₀ →ₗ[ℝ] H (interior A)) (Y₀ : E₀)
    (a₀ : Lp ℝ 2 (time T)) (z : Lp E₀ 2 (time T))
    (g : Lp (H (interior A)) 2 (time T)) (d₀ Z : Correction J T) where
  scale : Tendsto h atTop (𝓝 0)
  cell : ∀ n, Cells T (h n) (p n)
  fields : Fields (interior A) η
  weight : ∀ n, η → κ n × Fin m → ℝ
  cap : ℝ
  nonneg : 0 ≤ cap
  bound : ∀ n j i, |weight n j i| ≤ cap
  shift : Expansion A h fields weight
    (fun n i => ((s n).motion i).S) (fun n i => ((s n).motion i).F)
  wall : ∀ n, κ n → Wall J
  trace : ℕ → Correction J T
  step : ∀ n, StepWall (cell n) (wall n) (trace n)
  packet : Incoming f A h wall (fun n => (s n).incoming)
  weak : ∀ H : Correction J T →L[ℝ] ℝ,
    Tendsto (fun n => H (trace n)) atTop (𝓝 (H Z))
  U : Scalar (interior A) →L[ℝ] H (interior A)
  acts : ∀ u, ⇑(U u) =ᵐ[volume.restrict (interior A)] fun y => u y • V₀ y
  regular : Regular J₀
  normal : J₀ Y₀ = V₀
  e : η → E₀
  values : ∀ j, ⇑(J₀ (e j)) =ᵐ[volume.restrict (interior A)] fun x => vector (fields.value j x)
  velocity : ℕ → Lp E₀ 2 (time T)
  first : ∀ n, ∀ᵐ t ∂time T,
    velocity n t = drift (cell n) (s n).σ Y₀ e (weight n) t
  strong : Tendsto velocity atTop (𝓝 z)
  signal : ℕ → Lp ℝ 2 (time T)
  sample : ∀ n, ⇑(signal n) =ᵐ[time T] (s n).a
  amplitude : Tendsto signal atTop (𝓝 a₀)
  vorticity : ℕ → Scalar (interior A)
  curl_limit : Tendsto vorticity atTop (𝓝 ω₀)
  initial : ∀ n, (s n).U 0 = recover dom (vorticity n)
  forcing : Tendsto g' atTop (𝓝 g)
  error : ℕ → Lp ℝ 2 (time T)
  small : Tendsto error atTop (𝓝 0)
  value_error : ∀ n, ∀ᵐ t ∂time T, ∀ᵐ y ∂volume.restrict (Ico (0:ℝ) J),
    |background n t y - d₀ t y| ≤ ‖error n t‖
  off : ∀ n, ∀ᵐ t ∂volume.restrict (Icc b T), (s n).a t = 0
  quiet : ∀ n, ∀ᵐ t ∂volume.restrict (Icc b T), background n t = 0
  last : ∀ n i, ((cell n).J i).stop ≤ b

end SingleControl.ImpulseData
