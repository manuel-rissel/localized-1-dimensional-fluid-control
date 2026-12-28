module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MeanCorrectionSobolev
public import FlowAnalysis.ReturnCharacteristicSobolev

@[expose] public section

/-!
# Mean-preserving localized connection for the constructed return trajectory

The raw characteristic fields are the actual fields constructed from the
finite visiting schedule. A normalized bump corrects their actual Haar mean.
The resulting path and physical control are smooth and periodic, have exact
endpoint and mean constraints, obey the full raw linearized transport
equation, and satisfy endpoint-independent same-order Fourier Sobolev bounds.

The path is not claimed to be solenoidal here. Applying the genuine Helmholtz
projection and the corresponding localized pressure correction is a distinct
step. No Navier--Stokes existence or regularity assertion enters this module.
-/

noncomputable section

namespace FlowAnalysis.ReturnMeanConnection

open Set Periodization LocalTorusForcing TorusFourier TorusSobolev TorusSmooth
open SobolevLens CoreTransportSobolev PhysicalStress GlobalBackgroundEvolution PhysicalMean
open ReturnCharacteristicFields ReturnCharacteristicSobolev

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

def correctionData (d : ReturnCharacteristicData.Data ω)
    (b : NormalizedLocalizedBump.Data ω) : LocalizedMeanCorrection.Data ω where
  bump := b
  velocity := ReturnCharacteristicData.U d
  smooth := ReturnCharacteristicData.U_contDiff d
  periodic := ReturnCharacteristicData.U_periodic d
  solenoidal := ReturnCharacteristicData.U_divergence d

def path (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) : ℝ → Plane → Plane :=
  LocalizedMeanCorrection.field (correctionData d b) (rawPath d v₀ v₁) (physicalMean v₀)

def control (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) : ℝ → Plane → Plane :=
  LocalizedMeanCorrection.control (correctionData d b) (rawPath d v₀ v₁)
    (rawControl d v₀ v₁) (physicalMean v₀)

theorem path_contDiff (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (path d b v₀ v₁)) :=
  LocalizedMeanCorrection.field_smooth _ _ _ (rawPath_contDiff d v₀ v₁ h₀ h₁)

theorem control_contDiff (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (control d b v₀ v₁)) :=
  LocalizedMeanCorrection.control_smooth _ _ _ _ (rawPath_contDiff d v₀ v₁ h₀ h₁)
    (rawControl_contDiff d v₀ v₁ h₀ h₁)

theorem path_periodic (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p) (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p)
    (t : ℝ) (p : Plane) (k : Lattice) : path d b v₀ v₁ t (p + shift 1 k) = path d b v₀ v₁ t p :=
  LocalizedMeanCorrection.field_periodic _ _ _ (rawPath_periodic d v₀ v₁ hp₀ hp₁) t p k

theorem control_periodic (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p) (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p)
    (t : ℝ) (p : Plane) (k : Lattice) :
    control d b v₀ v₁ t (p + shift 1 k) = control d b v₀ v₁ t p :=
  LocalizedMeanCorrection.control_periodic _ _ _ _ (rawControl_periodic d v₀ v₁ hp₀ hp₁) t p k

theorem path_mean (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (t : ℝ) : physicalMean (path d b v₀ v₁ t) = physicalMean v₀ :=
  LocalizedMeanCorrection.field_mean _ _ _
    (fun s => (slice_contDiff _ (rawPath_contDiff d v₀ v₁ h₀ h₁) s).continuous) t

theorem path_initial (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) : path d b v₀ v₁ 0 = v₀ := by
  have he : rawPath d v₀ v₁ 0 = v₀ := funext (rawPath_initial d v₀ v₁)
  exact (LocalizedMeanCorrection.field_eq_at_same_mean (correctionData d b)
    (rawPath d v₀ v₁) (physicalMean v₀) 0 (congrArg physicalMean he)).trans he

theorem path_final (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) (hm : physicalMean v₁ = physicalMean v₀) : path d b v₀ v₁ 1 = v₁ := by
  have he : rawPath d v₀ v₁ 1 = v₁ := funext (rawPath_final d v₀ v₁)
  exact (LocalizedMeanCorrection.field_eq_at_same_mean (correctionData d b)
    (rawPath d v₀ v₁) (physicalMean v₀) 1 ((congrArg physicalMean he).trans hm)).trans he

theorem path_equation (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (v₀ v₁ : Plane → Plane) (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (t : ℝ) (p : Plane) :
    deriv (fun s => path d b v₀ v₁ s p) t +
      transport (ReturnCharacteristicData.U d t) (path d b v₀ v₁ t) p +
      transport (path d b v₀ v₁ t) (ReturnCharacteristicData.U d t) p = control d b v₀ v₁ t p :=
  LocalizedMeanCorrection.field_equation _ _ _ _ (rawPath_contDiff d v₀ v₁ h₀ h₁) t p
    (rawPath_equation d v₀ v₁ h₀ h₁ t p)

theorem control_tsupport_subset (d : ReturnCharacteristicData.Data ω)
    (b : NormalizedLocalizedBump.Data ω) (v₀ v₁ : Plane → Plane) (t : ℝ) :
    tsupport (control d b v₀ v₁ t) ⊆ toTorus ⁻¹' (tsupport d.χ ∪ tsupport b.value) := by
  intro p hp
  rcases LocalizedMeanCorrection.control_tsupport_subset (correctionData d b)
    (rawPath d v₀ v₁) (rawControl d v₀ v₁) (physicalMean v₀) t hp with h | h
  · exact Or.inl (rawControl_spatial_tsupport d v₀ v₁ t h)
  · exact Or.inr h

theorem control_quotient_tsupport_subset (d : ReturnCharacteristicData.Data ω)
    (b : NormalizedLocalizedBump.Data ω) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p) (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p)
    (t : ℝ) : tsupport (vectorContinuous (ofPeriodicPlanar (control d b v₀ v₁ t)
      (slice_contDiff _ (control_contDiff d b v₀ v₁ h₀ h₁) t)
      (control_periodic d b v₀ v₁ hp₀ hp₁ t))) ⊆ ω :=
  (GlobalBackgroundForces.quotient_tsupport_subset _ _ _ _
    (isClosed_closure.union isClosed_closure) (control_tsupport_subset d b v₀ v₁ t)).trans
      (union_subset d.χ_support b.localized)

def pathSobolev (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (n : ℕ) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p) (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p)
    (t : ℝ) : Sobolev (n : ℝ) :=
  planarSobolev n (path d b v₀ v₁ t) (slice_contDiff _ (path_contDiff d b v₀ v₁ h₀ h₁) t)
    (path_periodic d b v₀ v₁ hp₀ hp₁ t)

def controlSobolev (d : ReturnCharacteristicData.Data ω) (b : NormalizedLocalizedBump.Data ω)
    (n : ℕ) (v₀ v₁ : Plane → Plane)
    (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
    (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p) (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p)
    (t : ℝ) : Sobolev (n : ℝ) :=
  planarSobolev n (control d b v₀ v₁ t) (slice_contDiff _ (control_contDiff d b v₀ v₁ h₀ h₁) t)
    (control_periodic d b v₀ v₁ hp₀ hp₁ t)

/-- One constant is chosen before both endpoints and time. Every quantity is
the genuine Sobolev norm of the actual constructed path or physical control. -/
theorem exists_uniform_norm_bound (d : ReturnCharacteristicData.Data ω)
    (b : NormalizedLocalizedBump.Data ω) (S : Set ℝ) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ (v₀ v₁ : Plane → Plane)
      (h₀ : ContDiff ℝ (⊤ : ℕ∞) v₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) v₁)
      (hp₀ : ∀ p k, v₀ (p + shift 1 k) = v₀ p) (hp₁ : ∀ p k, v₁ (p + shift 1 k) = v₁ p),
      ‖pathSobolev d b n v₀ v₁ h₀ h₁ hp₀ hp₁ t‖ +
        ‖controlSobolev d b n v₀ v₁ h₀ h₁ hp₀ hp₁ t‖ ≤
          C * (‖planarSobolev n v₀ h₀ hp₀‖ + ‖planarSobolev n v₁ h₁ hp₁‖) := by
  obtain ⟨A, hA, ha⟩ := ReturnCharacteristicSobolev.exists_uniform_raw_norm_bound d S hS n
  obtain ⟨B, hB, hb⟩ := MeanCorrectionSobolev.exists_uniform_correction_bound (correctionData d b) S hS n
  refine ⟨B * (A + 1), mul_nonneg hB (by positivity), ?_⟩
  intro t ht v₀ v₁ h₀ h₁ hp₀ hp₁
  have hraw := ha t ht v₀ v₁ h₀ h₁ hp₀ hp₁
  have hm := norm_physicalMean_le_sobolev n v₀ h₀ hp₀
  have hc := hb (rawPath d v₀ v₁) (rawControl d v₀ v₁) (physicalMean v₀)
    (rawPath_contDiff d v₀ v₁ h₀ h₁) (rawControl_contDiff d v₀ v₁ h₀ h₁)
    (rawPath_periodic d v₀ v₁ hp₀ hp₁) (rawControl_periodic d v₀ v₁ hp₀ hp₁)
    (rawPath_equation d v₀ v₁ h₀ h₁) t ht
  apply hc.trans
  calc
    _ ≤ B * ((A + 1) * (‖planarSobolev n v₀ h₀ hp₀‖ + ‖planarSobolev n v₁ h₁ hp₁‖)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      change ‖rawPathSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t‖ +
        ‖rawControlSobolev d n v₀ v₁ h₀ h₁ hp₀ hp₁ t‖ + ‖physicalMean v₀‖ ≤ _
      nlinarith [norm_nonneg (planarSobolev n v₁ h₁ hp₁)]
    _ = _ := by ring

end FlowAnalysis.ReturnMeanConnection
