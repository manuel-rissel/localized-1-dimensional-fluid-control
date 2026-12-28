module
public import SingleControl.PulseRestartRealize
public import SingleControl.ImpulseDataLimit

/-! # Smooth mesh sequences and prescribed moment limits -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall (Correction wallPair wall)
open SingleControl.Calibration (Wall)
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.PassiveTrace (Packet)
open scoped ContDiff Topology InnerProductSpace

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {v : H1 (interior A)}
  {s : Switched.Stream} {T K B b γ δ J : ℝ} {l : VelocityInterpolation (interior A) K}
  {f : Frame J} {tube : Tube f A E δ}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ} {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {η : Type} [Fintype η] {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] {J₀ : E₀ →ₗ[ℝ] H (interior A)} {Y₀ : E₀}
  {z : Lp E₀ 2 (time T)} {a₀ : Lp ℝ 2 (time T)}
  {g : Lp (H (interior A)) 2 (time T)} {d₀ Z : Correction J T} {ω₀ : Scalar (interior A)}

/-- Physical data on each mesh. The passive solution is selected from the
independent normal and scalar inputs. No active solution is part of this
definition. -/
structure Family (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (s : Switched.Stream) (v : H1 (interior A)) (T γ B : ℝ) (h : ℕ → ℝ)
    (p : ∀ n, κ n × Fin m → Slot) where
  body : ℕ → Lp (H (interior A)) 2 (time T)
  amplitude : ℕ → ℝ → ℝ
  lift : ℕ → Flow
  normal : ∀ n, κ n × Fin m → ℝ → ℝ
  scalar : ∀ n, κ n × Fin m → Flow
  data : ∀ n, Inputs dom s v T γ (h n) B (p n) (⇑(body n))
    (amplitude n) (lift n) (normal n) (scalar n)
  background : ℕ → Correction J T
  on_wall : ∀ n, ∀ᵐ t ∂time T, ⇑(background n t) =ᵐ[volume.restrict (Ico (0:ℝ) J)]
    lift n t ∘ f.point
  initial : ℕ → Scalar (interior A)

def Family.passive (c : Family tube dom s v T γ B h p) (n : ℕ) :
    ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p n i) (c.normal n i) (c.scalar n i) :=
  ((c.data n).packets tube).choose

/-- Spatial test expansions, cell moments and convergence of the prescribed
data. The second moment uses the transported end of the passive packet. -/
structure Limits (c : Family tube dom s v T γ B h p) (η : Type) [Fintype η]
    (b : ℝ) (ω₀ : Scalar (interior A)) (J₀ : E₀ →ₗ[ℝ] H (interior A)) (Y₀ : E₀)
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
    (fun n i => ((c.data n).motion i).S) (fun n i => ((c.data n).motion i).F)
  wall : ∀ n, κ n → Wall J
  trace : ℕ → Correction J T
  step : ∀ n, StepWall (cell n) (wall n) (trace n)
  packet : Incoming f A h wall (fun n => (c.data n).added (c.passive n))
  weak : ∀ H : Correction J T →L[ℝ] ℝ,
    Tendsto (fun n => H (trace n)) atTop (𝓝 (H Z))
  regular : Regular J₀
  normal : J₀ Y₀ = v.val 0
  e : η → E₀
  values : ∀ j, ⇑(J₀ (e j)) =ᵐ[volume.restrict (interior A)] fun x => vector (fields.value j x)
  velocity : ℕ → Lp E₀ 2 (time T)
  first : ∀ n, ∀ᵐ t ∂time T,
    velocity n t = drift (cell n) (c.normal n) Y₀ e (weight n) t
  strong : Tendsto velocity atTop (𝓝 z)
  signal : ℕ → Lp ℝ 2 (time T)
  sample : ∀ n, ⇑(signal n) =ᵐ[time T] c.amplitude n
  amplitude : Tendsto signal atTop (𝓝 a₀)
  curl_limit : Tendsto c.initial atTop (𝓝 ω₀)
  forcing : Tendsto c.body atTop (𝓝 g)
  approx : Tendsto c.background atTop (𝓝 d₀)
  off : ∀ n, ∀ᵐ t ∂volume.restrict (Icc b T), c.amplitude n t = 0
  quiet : ∀ n, ∀ᵐ t ∂volume.restrict (Icc b T), c.background n t = 0
  last : ∀ n i, ((cell n).J i).stop ≤ b

end SingleControl.PulseRestart
