module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DerivativeEnergyCancellation

@[expose] public section

/-!
# Actual differentiated viscous dissipation

Every coordinate derivative word commutes with the actual smooth negative
Laplacian, as an equality of the original smooth quotient fields. The genuine
L2 integration-by-parts formula then identifies each differentiated viscous
pairing with the sum of two actual gradient energies. Summation over the
finite multi-index family gives the viscous contribution to the physical
derivative energy. The planar identities are connected through the existing
proved quotient realization. Solenoidality is needed only when the Leray
projection is included; no evolution or regularity theorem is assumed here.
-/

noncomputable section

namespace FlowAnalysis.StokesDerivativeEnergy

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev
open TorusLaplacian TorusSolenoidal PhysicalEnergy DerivativeEnergyCancellation
open ViscousProfiles CoreTransportSobolev Periodization PeriodicSobolev SobolevLens

abbrev Plane := ℝ × ℝ

/-- Commutation holds for the actual continuous smooth quotient fields,
not merely for a formal family of Fourier coefficients. -/
theorem vectorWord_negativeLaplacian_commute (u : SmoothVector) (js : List (Fin 2)) :
    vectorDerivativeWord (negativeLaplacianSmooth u) js =
      negativeLaplacianSmooth (vectorDerivativeWord u js) := by
  apply smoothVector_eq_of_fourier_eq
  intro k
  rw [vectorWord_fourier, negativeLaplacianSmooth_fourier,
    negativeLaplacianSmooth_fourier, vectorWord_fourier,
    smul_smul, smul_smul, mul_comm]

theorem vectorL2_word_negativeLaplacian_commute (u : SmoothVector) (js : List (Fin 2)) :
    vectorL2 (vectorDerivativeWord (negativeLaplacianSmooth u) js) =
      vectorL2 (negativeLaplacianSmooth (vectorDerivativeWord u js)) :=
  congrArg vectorL2 (vectorWord_negativeLaplacian_commute u js)

/-- Integration by parts after any actual coordinate derivative word. -/
theorem word_negativeLaplacian_inner (u v : SmoothVector) (js : List (Fin 2)) :
    inner ℂ (vectorL2 (vectorDerivativeWord (negativeLaplacianSmooth u) js))
      (vectorL2 (vectorDerivativeWord v js)) =
      inner ℂ (coordinateL2 (vectorDerivativeWord u js) 0)
        (coordinateL2 (vectorDerivativeWord v js) 0) +
      inner ℂ (coordinateL2 (vectorDerivativeWord u js) 1)
        (coordinateL2 (vectorDerivativeWord v js) 1) := by
  rw [vectorWord_negativeLaplacian_commute]
  exact negativeLaplacianSmooth_inner _ _

theorem word_negativeLaplacian_dissipation (u : SmoothVector) (js : List (Fin 2)) :
    (inner ℂ (vectorL2 (vectorDerivativeWord (negativeLaplacianSmooth u) js))
      (vectorL2 (vectorDerivativeWord u js))).re =
      ‖coordinateL2 (vectorDerivativeWord u js) 0‖ ^ 2 +
        ‖coordinateL2 (vectorDerivativeWord u js) 1‖ ^ 2 := by
  rw [vectorWord_negativeLaplacian_commute]
  exact negativeLaplacianSmooth_dissipation _

theorem word_negativeLaplacian_pairing_nonneg (u : SmoothVector) (js : List (Fin 2)) :
    0 ≤ (inner ℂ (vectorL2 (vectorDerivativeWord (negativeLaplacianSmooth u) js))
      (vectorL2 (vectorDerivativeWord u js))).re := by
  rw [word_negativeLaplacian_dissipation]
  positivity

/-- For solenoidal fields this is also the actual projected Stokes pairing. -/
theorem projected_word_negativeLaplacian_dissipation (u : SmoothVector)
    (hu : HasZeroDivergence u) (js : List (Fin 2)) :
    (inner ℂ (leray (vectorL2 (vectorDerivativeWord (negativeLaplacianSmooth u) js)))
      (vectorL2 (vectorDerivativeWord u js))).re =
      ‖coordinateL2 (vectorDerivativeWord u js) 0‖ ^ 2 +
        ‖coordinateL2 (vectorDerivativeWord u js) 1‖ ^ 2 := by
  rw [projected_word_pairing _ _ hu, word_negativeLaplacian_dissipation]

theorem projected_word_negativeLaplacian_pairing_nonneg (u : SmoothVector)
    (hu : HasZeroDivergence u) (js : List (Fin 2)) :
    0 ≤ (inner ℂ (leray (vectorL2 (vectorDerivativeWord (negativeLaplacianSmooth u) js)))
      (vectorL2 (vectorDerivativeWord u js))).re := by
  rw [projected_word_negativeLaplacian_dissipation u hu]
  positivity

/-- The genuine finite derivative-energy viscous pairing. -/
def derivativeViscousPairing (m : ℕ) (u : SmoothVector) : ℝ :=
  ∑ a : MultiIndex m, (inner ℂ (derivativeField m (negativeLaplacianSmooth u) a)
    (derivativeField m u a)).re

/-- Sum of the coordinate-gradient L2 energies of every actual derivative
represented by the finite multi-index family. -/
def derivativeDissipation (m : ℕ) (u : SmoothVector) : ℝ :=
  ∑ a : MultiIndex m,
    (‖coordinateL2 (vectorDerivativeWord u (coordinateIndices m a)) 0‖ ^ 2 +
      ‖coordinateL2 (vectorDerivativeWord u (coordinateIndices m a)) 1‖ ^ 2)

theorem derivativeViscousPairing_eq_dissipation (m : ℕ) (u : SmoothVector) :
    derivativeViscousPairing m u = derivativeDissipation m u := by
  apply Finset.sum_congr rfl
  intro a ha
  exact word_negativeLaplacian_dissipation u (coordinateIndices m a)

theorem derivativeDissipation_nonneg (m : ℕ) (u : SmoothVector) :
    0 ≤ derivativeDissipation m u :=
  Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem derivativeViscousPairing_nonneg (m : ℕ) (u : SmoothVector) :
    0 ≤ derivativeViscousPairing m u := by
  rw [derivativeViscousPairing_eq_dissipation]
  exact derivativeDissipation_nonneg m u

theorem viscosity_derivativeViscousPairing_nonneg (m : ℕ) (u : SmoothVector)
    {ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ ν * derivativeViscousPairing m u :=
  mul_nonneg hν (derivativeViscousPairing_nonneg m u)

theorem projected_derivativeViscousPairing_eq_dissipation (m : ℕ) (u : SmoothVector)
    (hu : HasZeroDivergence u) :
    (∑ a : MultiIndex m,
      (inner ℂ (leray (derivativeField m (negativeLaplacianSmooth u) a))
        (derivativeField m u a)).re) = derivativeDissipation m u := by
  apply Finset.sum_congr rfl
  intro a ha
  exact projected_word_negativeLaplacian_dissipation u hu (coordinateIndices m a)

theorem projected_derivativeViscousPairing_nonneg (m : ℕ) (u : SmoothVector)
    (hu : HasZeroDivergence u) :
    0 ≤ ∑ a : MultiIndex m,
      (inner ℂ (leray (derivativeField m (negativeLaplacianSmooth u) a))
        (derivativeField m u a)).re := by
  rw [projected_derivativeViscousPairing_eq_dissipation m u hu]
  exact derivativeDissipation_nonneg m u

/-- Physical coordinate words and the actual physical negative Laplacian
commute in their canonical L2 realization. -/
theorem physical_word_negativeLaplacian_commute (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (js : List (Fin 2)) :
    physicalL2 (planarWord (negativeLaplacian u) js)
      (planarWord_contDiff _ (negativeLaplacian_contDiff hu) js)
      (planarWord_periodic _ (negativeLaplacian_periodic hp) js) =
      physicalL2 (negativeLaplacian (planarWord u js))
        (negativeLaplacian_contDiff (planarWord_contDiff u hu js))
        (negativeLaplacian_periodic (planarWord_periodic u hp js)) := by
  change vectorL2 _ = vectorL2 _
  rw [← ofPeriodicPlanar_planarWord (negativeLaplacian u)
      (negativeLaplacian_contDiff hu) (negativeLaplacian_periodic hp) js,
    ofPeriodicPlanar_negativeLaplacian u hu hp,
    ofPeriodicPlanar_negativeLaplacian (planarWord u js)
      (planarWord_contDiff u hu js) (planarWord_periodic u hp js),
    ← ofPeriodicPlanar_planarWord u hu hp js,
    vectorWord_negativeLaplacian_commute]

theorem physical_word_viscous_dissipation (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (js : List (Fin 2)) :
    (inner ℂ
      (physicalL2 (planarWord (negativeLaplacian u) js)
        (planarWord_contDiff _ (negativeLaplacian_contDiff hu) js)
        (planarWord_periodic _ (negativeLaplacian_periodic hp) js))
      (physicalL2 (planarWord u js) (planarWord_contDiff u hu js)
        (planarWord_periodic u hp js))).re =
      ‖coordinateL2 (vectorDerivativeWord (ofPeriodicPlanar u hu hp) js) 0‖ ^ 2 +
        ‖coordinateL2 (vectorDerivativeWord (ofPeriodicPlanar u hu hp) js) 1‖ ^ 2 := by
  change (inner ℂ (vectorL2 _) (vectorL2 _)).re = _
  rw [← ofPeriodicPlanar_planarWord (negativeLaplacian u)
      (negativeLaplacian_contDiff hu) (negativeLaplacian_periodic hp) js,
    ofPeriodicPlanar_negativeLaplacian u hu hp,
    ← ofPeriodicPlanar_planarWord u hu hp js]
  exact word_negativeLaplacian_dissipation _ js

theorem physical_word_viscous_pairing_nonneg (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (js : List (Fin 2)) :
    0 ≤ (inner ℂ
      (physicalL2 (planarWord (negativeLaplacian u) js)
        (planarWord_contDiff _ (negativeLaplacian_contDiff hu) js)
        (planarWord_periodic _ (negativeLaplacian_periodic hp) js))
      (physicalL2 (planarWord u js) (planarWord_contDiff u hu js)
        (planarWord_periodic u hp js))).re := by
  rw [physical_word_viscous_dissipation u hu hp js]
  positivity

theorem physical_derivativeViscousPairing_nonneg (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p) :
    0 ≤ ∑ a : MultiIndex m,
      (inner ℂ
        (physicalL2 (planarWord (negativeLaplacian u) (coordinateIndices m a))
          (planarWord_contDiff _ (negativeLaplacian_contDiff hu) (coordinateIndices m a))
          (planarWord_periodic _ (negativeLaplacian_periodic hp) (coordinateIndices m a)))
        (physicalL2 (planarWord u (coordinateIndices m a))
          (planarWord_contDiff u hu (coordinateIndices m a))
          (planarWord_periodic u hp (coordinateIndices m a)))).re :=
  Finset.sum_nonneg (fun a _ =>
    physical_word_viscous_pairing_nonneg u hu hp (coordinateIndices m a))

/-- The form used by finite derivative-energy evolution: both operands are
the actual derivativeField families of the original physical fields. -/
theorem physical_derivativeField_viscous_pairing_nonneg (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p) :
    0 ≤ ∑ a : MultiIndex m,
      (inner ℂ
        (derivativeField m (ofPeriodicPlanar (negativeLaplacian u)
          (negativeLaplacian_contDiff hu) (negativeLaplacian_periodic hp)) a)
        (derivativeField m (ofPeriodicPlanar u hu hp) a)).re := by
  rw [ofPeriodicPlanar_negativeLaplacian u hu hp]
  exact derivativeViscousPairing_nonneg m (ofPeriodicPlanar u hu hp)

end FlowAnalysis.StokesDerivativeEnergy
