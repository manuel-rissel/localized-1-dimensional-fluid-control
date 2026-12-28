module

public import SingleControl.CollarMultiplier
public import SingleControl.CalibrationPrefix
public import SingleControl.SignedPassiveRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The common normalized wall functional for a sequence of calibrated slots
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


/-- One spatial limit, before any choice of temporal coefficients or
further subsequences. -/
def Normalized (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (y : Cone.Rough.BoundaryData c) (e : Calibration.Wall L)
    (h : ℕ → ℝ) (z : ℕ → Scalar (interior A)) : Prop :=
  ∀ v, Tendsto (fun i => Calibration.normalized dom (z i) (h i) v) atTop
    (𝓝 (functional dom y v + Calibration.wallLoad tube dom e v))

theorem Normalized.subseq (hn : Normalized tube dom y e h z)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    Normalized tube dom y e (h ∘ p) (z ∘ p) :=
  fun v => (hn v).comp hp

theorem incoming_data (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (v₀ : Setup f c p φ) (hψ : Inlet.Trace c ψ) (hy : ⇑y =ᵐ[Cone.Inlet.ds c] ψ)
    (hB : 0 ≤ B) (hr : 0 < lo) (hR : 0 < hi) (hg : 0 < gain) (hT : 0 < T)
    (ht : Tendsto h atTop (𝓝[>] 0))
    (src : ∀ n, Signed.TiledSource tube dom v₀ prep B₀ K Z τ T (gain*h n)
      M gain lo hi B J O (fullTrace f v₀.θ ψ))
    (hp : ∀ n, Signed.Calibrated dom c p v₀.Y₀ f E δ B v₀.θ B₀ K Z τ T M
      gain (h n) C (duration n) (Q n)) :
    ∃ (e : Calibration.Wall L) (p : ℕ → ℕ), StrictMono p ∧
      ‖e‖ ≤ Calibration.correctionConstant gain M B J lo hi * T * Real.sqrt L ∧
      Normalized tube dom y e (h ∘ p) (fun n => Q (p n) (src (p n)).unit) :=
  Calibration.normalized_subsequence (z := fun n => Q n (src n).unit) tube dom v₀.aligned
    hψ hy hB hr hR hg hT ht (Eventually.of_forall fun n => (src n).sent (hp n))

end SingleControl.CollarWave
