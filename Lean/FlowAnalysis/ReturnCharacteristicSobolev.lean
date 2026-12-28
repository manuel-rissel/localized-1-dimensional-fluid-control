module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ReturnCharacteristicCoefficients

@[expose] public section

/-!
# Uniform same-order Sobolev estimates for the actual raw control construction

The coefficient families are the proved characteristic coefficients of
ReturnCharacteristicCoefficients.  Every norm concerns the literal raw path
or physical raw control.  One constant is chosen before the compact-set time
and both endpoint fields, and the same Sobolev order appears on both sides.
-/

noncomputable section

namespace FlowAnalysis.ReturnCharacteristicSobolev

open Set Periodization LocalTorusForcing TorusFourier TorusSobolev CoreTransportSobolev
open ReturnCharacteristicData ReturnCharacteristicFields ReturnCharacteristicCoefficients

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

def rawPathSobolev (d : Data ω) (n : ℕ) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
    (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x) (t : ℝ) : Sobolev (n : ℝ) :=
  planarSobolev n (rawPath d v₀ v₁ t)
    ((rawPath_contDiff d v₀ v₁ h₀ h₁).comp (f := fun x : Plane => (t, x))
      (contDiff_const.prodMk contDiff_id))
    (rawPath_periodic d v₀ v₁ hp₀ hp₁ t)

def rawControlSobolev (d : Data ω) (n : ℕ) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
    (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x) (t : ℝ) : Sobolev (n : ℝ) :=
  planarSobolev n (rawControl d v₀ v₁ t)
    ((rawControl_contDiff d v₀ v₁ h₀ h₁).comp (f := fun x : Plane => (t, x))
      (contDiff_const.prodMk contDiff_id))
    (rawControl_periodic d v₀ v₁ hp₀ hp₁ t)

theorem rawPathSobolev_eq_endpoint (d : Data ω) (n : ℕ) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
    (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x) (t : ℝ) :
    rawPathSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t =
      ProjectedReturnSobolev.endpointSobolev d.word (pathLeft d) (pathRight d)
        n v₀ v₁ h₀ h₁ hp₀ hp₁ t := by
  unfold rawPathSobolev ProjectedReturnSobolev.endpointSobolev
  congr 1
  exact funext (rawPath_eq_endpointField d v₀ v₁ t)

theorem rawControlSobolev_eq_endpoint (d : Data ω) (n : ℕ) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
    (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x) (t : ℝ) :
    rawControlSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t =
      ProjectedReturnSobolev.endpointSobolev d.word (controlLeft d) (controlRight d)
        n v₀ v₁ h₀ h₁ hp₀ hp₁ t := by
  unfold rawControlSobolev ProjectedReturnSobolev.endpointSobolev
  congr 1
  exact funext (rawControl_eq_endpointField d v₀ v₁ t)

/-- Actual path and actual physical control, both in H^n, with one constant
independent of compact-set time and of both endpoint fields. -/
theorem exists_uniform_raw_norm_bound (d : Data ω) (S : Set ℝ) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ (v₀ v₁ : Plane → Plane)
      (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
      (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
      (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x),
      ‖rawPathSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t‖ +
        ‖rawControlSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t‖ ≤
          C * (‖planarSobolev n v₀ h₀ hp₀‖ + ‖planarSobolev n v₁ h₁ hp₁‖) := by
  obtain ⟨A, hA, ha⟩ := ProjectedReturnSobolev.exists_uniform_norm_bound
    d.word (pathLeft d) (pathRight d) S hS n
  obtain ⟨B, hB, hb⟩ := ProjectedReturnSobolev.exists_uniform_norm_bound
    d.word (controlLeft d) (controlRight d) S hS n
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro t ht v₀ v₁ h₀ h₁ hp₀ hp₁
  rw [rawPathSobolev_eq_endpoint, rawControlSobolev_eq_endpoint]
  exact (add_le_add (ha t ht v₀ v₁ h₀ h₁ hp₀ hp₁)
    (hb t ht v₀ v₁ h₀ h₁ hp₀ hp₁)).trans_eq (by ring)

theorem exists_return_interval_raw_norm_bound (d : Data ω) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (v₀ v₁ : Plane → Plane)
      (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
      (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
      (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x),
      ‖rawPathSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t‖ +
        ‖rawControlSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t‖ ≤
          C * (‖planarSobolev n v₀ h₀ hp₀‖ + ‖planarSobolev n v₁ h₁ hp₁‖) :=
  exists_uniform_raw_norm_bound d (Icc 0 1) isCompact_Icc n

theorem exists_return_interval_projected_path_bound (d : Data ω) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (v₀ v₁ : Plane → Plane)
      (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
      (hp₀ : ∀ x k, v₀ (x + shift 1 k) = v₀ x)
      (hp₁ : ∀ x k, v₁ (x + shift 1 k) = v₁ x),
      ‖projection (n : ℝ) (rawPathSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t)‖ +
        ‖rawControlSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t‖ ≤
          C * (‖planarSobolev n v₀ h₀ hp₀‖ + ‖planarSobolev n v₁ h₁ hp₁‖) := by
  obtain ⟨C, hC, hb⟩ := exists_return_interval_raw_norm_bound d n
  refine ⟨C, hC, fun t ht v₀ v₁ h₀ h₁ hp₀ hp₁ => ?_⟩
  exact (add_le_add (projection_norm_le (n : ℝ)
    (rawPathSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t)) le_rfl).trans
    (hb t ht v₀ v₁ h₀ h₁ hp₀ hp₁)

end FlowAnalysis.ReturnCharacteristicSobolev
