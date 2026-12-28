module
public import SingleControl.CalibrationCorrection
public import SingleControl.PulseMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The signed first-moment formula on the active branches -/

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

variable {A₀ : ℝ} {κ₀ ψ φ : ℝ → ℝ}

variable (g : Tiles L ℓ r R A₀ p u a κ₀ ψ φ)

variable (P : Packet f A E δ Y p B K θ ℓ ρ e u a W)
variable {h : ℝ}

/-- The constant in the quadratic remainder is independent of the number
of windows, of the cut angle and of the mesh. The same correction
density works on every smooth Dirichlet test. -/
theorem calibrated (tube : Tube f A E δ) (hξ : ContDiff ℝ ∞ ξ)
    (hw : ∀ s, ξ (f.point s) = 0) (M K : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 < R)
    (hA : 0 < A₀) :
    ∃ C ≥ 0, ∀ {ι : Type} [Fintype ι] {θ ℓ ρ e h : ℝ} {u : ι → ℝ} {a : ι → ℝ → ℝ}
      {b : ℝ → ℝ} {p : Preparation b} {Y : Plane → Plane} {W : Flow}
      {S : Set Plane} {F : Plane → Plane} {κ₀ ψ φ : ℝ → ℝ},
      Packet f A E δ Y p B K θ ℓ ρ e u a W → Selection f A S F θ ℓ ρ M a κ₀ →
      0 < h → ℓ = A₀*h → ∀ g : Tiles L ℓ r R A₀ p u a κ₀ ψ φ,
        |(∫ x in interior A, pull S F ξ x * W e x) +
          h*(∫ s in Ico (0:ℝ) L, f.normal ξ s*(ψ s + correction f S F W δ e g s))| ≤ C*h^2 := by
  obtain ⟨C,hC,hc⟩ := pairing tube hξ hw M hB K
  obtain ⟨hf,D,hD,hd⟩ := regular_normal f hξ
  have hL := f.length
  refine ⟨C*A₀^2 + D*R*A₀*(R/r*R+R)*L,by positivity,?_⟩
  intro ι _ θ ℓ ρ e h u a b p Y W S F κ₀ ψ φ P m hh he g
  have ha := hc P m.moves
  rw [corrected_eq g P m he hf] at ha
  have ht := mul_le_mul_of_nonneg_left (g.paired hf hd hD hL) hh.le
  rw [← abs_of_pos hh] at ht
  rw [← abs_mul,abs_of_pos hh] at ht
  refine (abs_le.mpr ?_)
  rw [abs_le] at ha ht
  have h₁ : ℓ^2 = A₀^2*h^2 := by rw [he,mul_pow]
  rw [h₁] at ha
  simp only [he] at ht
  constructor <;> linarith only [ha.1,ha.2,ht.1,ht.2]

open LocalizedBoundary LocalizedBoundary.Spatial

theorem Packet.transported {D : Set Plane} {d : ℝ} {q z : Scalar (interior A)}
    (P : Packet f A E δ Y p B K θ ℓ ρ e u a W)
    (step : Motion.Step (interior A) S D F d) (m : Motion.Moves S D F q z)
    (hq : ⇑q =ᵐ[volume.restrict (interior A)] W e) (hξ : Continuous ξ) :
    (∫ y in interior A, ξ y * z y) = ∫ x in interior A, pull S F ξ x * W e x := by
  have hi : MemLp ξ 2 (volume.restrict (interior A)) :=
    by
      have : IsFiniteMeasure (volume.restrict A) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact P.tube.compact.measure_lt_top⟩
      obtain ⟨N,hN⟩ := P.tube.compact.exists_bound_of_continuousOn hξ.continuousOn
      have hh : MemLp ξ 2 (volume.restrict A) := MemLp.of_bound hξ.aestronglyMeasurable N
        ((ae_restrict_mem P.tube.compact.measurableSet).mono (fun _ hx => hN _ hx))
      exact hh.mono_measure (Measure.restrict_mono_set _ interior_subset)
  exact (step.adjoint m hi).trans (integral_congr_ae (hq.mono fun _ hx => congrArg (_ * ·) hx))

end SingleControl.Calibration
