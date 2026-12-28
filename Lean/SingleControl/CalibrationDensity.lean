module
public import SingleControl.CalibrationError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The measured correction density before testing -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {θ : ℝ} {p : Preparation b} {g : Geometry q δ B} {v : Field}

variable {κ k M : ℝ} {H V : ℝ → ℝ}

open SingleControl.Pulse.Cartesian
open LocalizedBoundary.Spatial (Plane)
variable {A E S : Set Plane} {F : Plane → Plane} {f : Frame L} {ξ : Plane → ℝ}

variable {Y : Plane → Plane} {W : Flow}

variable (P : Packet f A E δ Y p B K θ ℓ ρ e u a W)

variable {κ₀ : ℝ → ℝ} {A₀ : ℝ}

/-- The displacements are measured from the wall point having the
original label. Lost points have zero projected depth. -/
structure Selection (f : Frame L) (A S : Set Plane) (F : Plane → Plane)
    (θ ℓ ρ M : ℝ) (a : ι → ℝ → ℝ) (κ₀ : ℝ → ℝ) : Prop where
  moves : Moves A S F ℓ M
  bound : ∀ s, |κ₀ s| ≤ M
  curvature : ∀ s, |f.k s| ≤ M
  rect : ∀ s i, a i s ≠ 0 → ∀ z ∈ Icc θ (1/θ),
    |projected f S F s (ρ*z) - ℓ*κ₀ s| ≤ M*θ*ℓ

def effective (f : Frame L) (S : Set Plane) (F : Plane → Plane) (W : Flow)
    (δ e A₀ ℓ s : ℝ) := A₀*(moment f S F W δ e s / ℓ)

def nominal (p : Preparation b) (u : ι → ℝ) (a : ι → ℝ → ℝ) (κ₀ : ℝ → ℝ) (A₀ s : ℝ) :=
  A₀ * (κ₀ s * ∑ i, a i s * p.M₀ (u i))

theorem Selection.heights (m : Selection f A S F θ ℓ ρ M a κ₀)
    (p : Preparation b) (u : ι → ℝ) (hθ : 0 < θ) (hℓ : 0 < ℓ) (s : ℝ) (δ : ℝ) :
    Heights θ ℓ ρ δ (2*M) (κ₀ s) (p.model a u 1 s) (projected f S F s) := by
  have hM := m.moves.one
  refine ⟨by linarith,(m.bound s).trans (by linarith),projected_measurable m.moves f s,
    fun d hd => m.moves.growth f hℓ s hd.1,?_⟩
  intro z hz hv
  obtain ⟨i,hi⟩ : ∃ i, a i s ≠ 0 := by
    by_contra! h
    exact hv (Finset.sum_eq_zero fun i _ => by rw [h i,zero_mul])
  have := zero_le_one.trans hM
  exact (m.rect s i hi z hz).trans (by linarith [show 0 ≤ M*θ*ℓ by positivity])

include P

theorem Packet.effective_measurable (m : Moves A S F ℓ M) (A₀ : ℝ) :
    Measurable (effective f S F W δ e A₀ ℓ) :=
  measurable_const.mul ((P.moment_measured m).div_const _)

theorem Packet.effective_bound (m : Selection f A S F θ ℓ ρ M a κ₀)
    (hA : 0 ≤ A₀) (s : ℝ) :
    |effective f S F W δ e A₀ ℓ s - nominal p u a κ₀ A₀ s| ≤
      A₀ * momentConstant (2*M) B K * θ := by
  have hh := m.heights p u P.angle.1 P.windows.width s δ
  have hκ : |f.k s| ≤ 2*M := (m.curvature s).trans (by linarith [m.moves.one])
  have h := P.decay.first_moment P.windows P.nn P.tube.small P.fine.le P.width
    P.angle P.radius P.boundary P.slot hh hκ
  rw [effective,nominal,← mul_sub,abs_mul,abs_of_nonneg hA,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hA

end SingleControl.Calibration
