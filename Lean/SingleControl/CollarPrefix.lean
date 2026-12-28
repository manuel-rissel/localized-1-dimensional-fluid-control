module

public import SingleControl.CollarIncoming
public import SingleControl.CalibrationReceiving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Passing the calibrated spatial limit to every moving temporal signal
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open MeasureTheory Planar.ArcControl Cone.Rough Cone.Passive Pulse
open scoped InnerProductSpace

variable {A Γ E : Set Plane} {L δ θ τ t T gain lo hi B M J O C a b R : ℝ}
  {c : Arcs (interior A) Γ} {p : Densities c} {f : Frame L}
  {dom : Domain (interior A) Γ} {tube : Tube f A E δ}
  {φ ψ ν : ℝ → ℝ} {y : Cone.Rough.BoundaryData c} {v₀ : Setup f c p φ}
  {prep : Calibration.Preparation ν} {K : Set ℝ} {B₀ : Inlet.Band p t}
  {Z : Inlet.Fibre p t → Prop}
  {h duration : ℕ → ℝ} {N : ℕ → ℕ} {σ : ∀ n, Fin (N n) → Slot}
  {Q : ℕ → Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {z : ℕ → Scalar (interior A)} {e : Calibration.Wall L}


variable {β : ℝ → ℝ} {β' : ℕ → ℝ → ℝ}

theorem Normalized.prefix (hn : Normalized tube dom y e h z)
    (ht : Tendsto h atTop (𝓝[>] 0))
    (hm : ∀ n, a + N n*h n = b)
    (hs : ∀ n j, (σ n j).stop ∈ Ioc (a+h n*j.val) (a+h n*j.val+h n))
    (hc : Continuous β) (hu : TendstoUniformlyOn β' β atTop (Icc a b))
    (v : Scalar (interior A)) (τ : ℝ) :
    Tendsto (fun i => ∑ j, if (σ i j).stop ≤ τ then
      ⟪recover dom (β' i (σ i j).stop • z i),recover dom v⟫_ℝ else 0) atTop
      (𝓝 (∫ t in Ioc a b ∩ Iic τ, β t *
        (functional dom y v + Calibration.wallLoad tube dom e v))) :=
  Calibration.incoming_prefix dom (N := N) (s := fun n i => (σ n i).stop)
    ht (Eventually.of_forall hm) (Eventually.of_forall hs) hc hu (hn v) τ

variable {γ ν₀ T₀ C₀ : ℝ} {Δ : ℕ → ℝ} {r : Lp ℝ 2 (time T₀)}
  {l : VelocityInterpolation (interior A) R} {d : Signals c T₀}
  {F : ℕ → Load (interior A) T₀}
  {D : ℕ → Cone.Rough.V (interior A) T₀ →L[ℝ] Load (interior A) T₀}

theorem Normalized.receiving (hn : Normalized tube dom y e h z)
    (g : ∀ n, Calibration.Cut dom T₀ (Δ n) γ (h n) ν₀ C₀ (σ n) l (F n) (D n))
    (ht : Tendsto h atTop (𝓝[>] 0))
    (hm : ∀ n, a + N n*h n = b)
    (hs : ∀ n j, (σ n j).stop ∈ Ioc (a+h n*j.val) (a+h n*j.val+h n))
    (hc : Continuous β) (hu : TendstoUniformlyOn β' β atTop (Icc a b))
    (hr : ⇑r =ᵐ[time T₀] (Ioc a b).indicator β)
    (hg : ⇑d =ᵐ[time T₀] (Ioc a b).indicator (fun t => β t • y)) (ha : 0 ≤ a)
    (hp : ∀ n j, (g n).incoming j = β' n (σ n j).stop • z n) :
    Calibration.Receiving g
      (Calibration.targetLoad dom d + Calibration.errorLoad tube dom e r) :=
  Calibration.frozen_receiving g tube e β hr hg ha hp (hn.prefix ht hm hs hc hu)

end SingleControl.CollarWave
