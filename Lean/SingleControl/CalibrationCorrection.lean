module
public import SingleControl.CalibrationCancellation
public import SingleControl.PulseDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The calibrated source as a test-independent bounded correction -/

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

def correction (f : Frame L) (S : Set Plane) (F : Plane → Plane) (W : Flow) (δ e : ℝ)
    (g : Tiles L ℓ r R A₀ p u a κ₀ ψ φ) (s : ℝ) :=
  effective f S F W δ e A₀ ℓ s - (ψ s + g.deviation s)

def correctionConstant (A₀ M B K r R : ℝ) :=
  A₀ * momentConstant (2*M) B K + R/r*R*(R/r)

include P

theorem measured_correction (m : Selection f A S F θ ℓ ρ M a κ₀) :
    Measurable (correction f S F W δ e g) :=
  (P.effective_measurable m.moves A₀).sub (g.trace.add g.measured_deviation)

theorem correction_bound (m : Selection f A S F θ ℓ ρ M a κ₀) (hs : s ∈ Ico (0:ℝ) L) :
    |correction f S F W δ e g s| ≤ correctionConstant A₀ M B K r R * θ := by
  have hr := g.lo
  have hR := g.hi
  have hw : ℓ ≤ θ := P.width.trans (by nlinarith [P.angle.1,P.angle.2])
  rw [correction,correctionConstant,add_mul]
  exact (abs_sub_le _ (nominal p u a κ₀ A₀ s) _).trans
    (add_le_add (P.effective_bound m g.gain.le s)
      ((g.nominal_bound hs).trans (mul_le_mul_of_nonneg_left hw (by positivity))))

theorem corrected_integrable (m : Selection f A S F θ ℓ ρ M a κ₀)
    {n : ℝ → ℝ} (hc : Continuous n) :
    IntegrableOn (fun s => n s*(ψ s + correction f S F W δ e g s)) (Ico (0:ℝ) L) := by
  have hn := (hc.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc (a := (0:ℝ)) (b := L))).mono_set Ico_subset_Icc_self
  have hh := hn.bdd_mul (g.trace.add (measured_correction g P m)).aestronglyMeasurable
    (c := R + correctionConstant A₀ M B K r R * θ) (by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      exact (abs_add_le _ _).trans (add_le_add (g.bounded s hs) (correction_bound g P m hs)))
  exact hh.congr (Eventually.of_forall fun s => mul_comm _ _)

theorem corrected_eq (m : Selection f A S F θ ℓ ρ M a κ₀)
    (he : ℓ = A₀*h) {n : ℝ → ℝ} (hc : Continuous n) :
    (∫ s in Ico (0:ℝ) L, n s*moment f S F W δ e s) =
      h*(∫ s in Ico (0:ℝ) L, n s*(ψ s + correction f S F W δ e g s)) +
      h*(∫ s in Ico (0:ℝ) L, n s*g.deviation s) := by
  rw [← mul_add,← integral_add (corrected_integrable g P m hc) (g.dev_integrable hc),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
  unfold correction effective
  have hℓ := P.windows.width
  field_simp
  linear_combination n s * moment f S F W δ e s * he

omit P in
theorem regular_normal (f : Frame L) (hξ : ContDiff ℝ ∞ ξ) :
    Continuous (f.normal ξ) ∧ ∃ D ≥ 0,
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L, |f.normal ξ s-f.normal ξ t| ≤ D*|s-t| := by
  have hc : ContDiff ℝ 1 (f.normal ξ) :=
    ((hξ.fderiv_right (m := 1) (by simp)).comp (f.smooth_point.of_le (by simp))).clm_apply
      (f.smooth_normal.of_le (by simp))
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
    (hc.continuous_fderiv one_ne_zero).continuousOn
  exact ⟨hc.continuous,D,(norm_nonneg _).trans (hD 0 ⟨le_rfl,f.length.le⟩),
    fun s hs t ht => (convex_Icc _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => hc.differentiable one_ne_zero _) hD ht hs⟩

end SingleControl.Calibration
