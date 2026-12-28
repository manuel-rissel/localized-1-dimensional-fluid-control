module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalHighBootstrap
public import FlowAnalysis.NonlinearEnstrophy

/-!
# Cancellation in the first derivative energy

In dimension two the three terms in the order-one energy pairing consist
of the energy pairing and the two terms of the enstrophy pairing. The
projection may be removed because every differentiated test is solenoidal.
This is the low-order replacement for the higher-order commutator estimate.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedStability

open FlowAnalysis RealSmoothSobolev PhysicalStress PhysicalHighBootstrap
open PhysicalHighEnergy PhysicalEnergy CoreTransportSobolev SobolevLens
open PeriodicSobolev SmoothSobolev ViscousProfiles DerivativeEnergyCancellation
open TorusSmooth TorusFourier TorusLaplacian

private theorem sum_one (f : MultiIndex 1 → ℝ) :
    ∑ i, f i = f ⟨(0, 0), by decide⟩ +
      (f ⟨(1, 0), by decide⟩ + f ⟨(0, 1), by decide⟩) := by
  have h : (Finset.univ : Finset (MultiIndex 1)) =
      {⟨(0, 0), by decide⟩, ⟨(1, 0), by decide⟩, ⟨(0, 1), by decide⟩} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

theorem nonlinearPairing_one (u : SmoothField)
    (hu : ∀ p, divergence (u : ℝ × ℝ → ℝ × ℝ) p = 0) :
    nonlinearPairing 1 u = 0 := by
  let U := ofPeriodicPlanar u (smooth _) (periodic _)
  let F := ofPeriodicPlanar (transport u u) (transport_contDiff (smooth u) (smooth u))
    (transport_periodic (periodic u) (periodic u))
  have he : inner ℂ (vectorL2 F) (vectorL2 U) = 0 :=
    transport_inner_zero u u (smooth _) (smooth _) (periodic _) (periodic _) hu
  have hs : inner ℂ (vectorL2 F) (vectorL2 (negativeLaplacianSmooth U)) = 0 := by
    unfold U
    rw [← ofPeriodicPlanar_negativeLaplacian]
    exact NonlinearEnstrophy.transport_stokes_inner_zero u (smooth _) (periodic _) hu
  have hd := TorusSolenoidal.ofPeriodicPlanar_hasZeroDivergence u (smooth _) (periodic _) hu
  unfold nonlinearPairing transportDerivativePairing derivativeField
  simp only [projected_word_pairing _ _ hd]
  rw [sum_one]
  change (inner ℂ (vectorL2 F) (vectorL2 U)).re +
    ((inner ℂ (coordinateL2 F 0) (coordinateL2 U 0)).re +
      (inner ℂ (coordinateL2 F 1) (coordinateL2 U 1)).re) = 0
  rw [he, Complex.zero_re, zero_add, ← Complex.add_re]
  rw [← inner_conj_symm (𝕜 := ℂ) (coordinateL2 F 0),
      ← inner_conj_symm (𝕜 := ℂ) (coordinateL2 F 1),
      ← map_add, ← negativeLaplacianSmooth_inner, inner_conj_symm, hs, Complex.zero_re]

end ControlFoundations.ForcedStability
