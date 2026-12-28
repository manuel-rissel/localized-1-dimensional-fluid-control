module
public import SingleControl.ImpulseDataLoad

/-! # Pulse data in the finite-dimensional drift and physical wall spaces -/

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
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]

/-- The coordinates include the background. The equality of multipliers is
the cell drift identity in the physical equation. The second wall datum is
the strongly approximated background, distinct from the weak packet limit. -/
structure Data (tube : Tube f A E δ)
    (r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n))
    (η : Type) [Fintype η] (b : ℝ) (x : H (interior A))
    (J₀ : E₀ →ₗ[ℝ] H (interior A)) (z : Lp E₀ 2 (time T))
    (g : Lp (H (interior A)) 2 (time T)) (d₀ Z : Correction J T) where
  scale : Tendsto h atTop (𝓝 0)
  cell : ∀ n, Cells T (h n) (p n)
  fields : Fields (interior A) η
  weight : ∀ n, η → κ n × Fin m → ℝ
  cap : ℝ
  nonneg : 0 ≤ cap
  bound : ∀ n j i, |weight n j i| ≤ cap
  shift : Expansion A h fields weight
    (fun n i => ((r n).motion i).S) (fun n i => ((r n).motion i).F)
  wall : ∀ n, κ n → Wall J
  trace : ℕ → Correction J T
  step : ∀ n, StepWall (cell n) (wall n) (trace n)
  packet : Incoming f A h wall (fun n => (r n).incoming)
  weak : ∀ H : Correction J T →L[ℝ] ℝ,
    Tendsto (fun n => H (trace n)) atTop (𝓝 (H Z))
  U : Scalar (interior A) →L[ℝ] H (interior A)
  acts : ∀ u, ⇑(U u) =ᵐ[volume.restrict (interior A)] fun y => u y • V₀ y
  coord : ℕ → Lp E₀ 2 (time T)
  regular : Regular J₀
  total : ∀ n, Multiplies T (flow J₀ (coord n)) (fun t =>
    (r n).N t + (cell n).effective (r n).σ U fields (weight n) t)
  size : ℝ
  positive : 0 ≤ size
  uniform : ∀ n, ∀ᵐ t ∂time T, ‖coord n t‖ ≤ size
  strong : Tendsto coord atTop (𝓝 z)
  start : Tendsto (fun n => (r n).U 0) atTop (𝓝 x)
  force : ℕ → Lp (H (interior A)) 2 (time T)
  forcing : Tendsto force atTop (𝓝 g)
  background : ℕ → Correction J T
  approx : Tendsto background atTop (𝓝 d₀)
  equation : ∀ n, G n = load tube dom (force n) (background n)
  off : ∀ n, ∀ᵐ t ∂volume.restrict (Icc b T), (r n).a t = 0
  quiet : ∀ n, ∀ᵐ t ∂volume.restrict (Icc b T), background n t = 0
  last : ∀ n i, (p n i).stop ≤ b

end SingleControl.ImpulseData
