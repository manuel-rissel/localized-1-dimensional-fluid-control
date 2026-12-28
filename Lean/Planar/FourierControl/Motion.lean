module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Generation
public import FlowAnalysis.SmoothForcedStability

/-! # Translation symmetries of smooth Euler and Navier–Stokes trajectories -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open PhysicalControlReachability (rhs)
open PhysicalTranslation PhysicalTranslatedControl SmoothForcedStability

/-- Smooth spatial fields, with the evolution equation imposed at every
integer Sobolev order. Viscosity zero gives the Euler equation. -/
structure Motion (ν T : ℝ) (u F : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc (0:ℝ) T, u t ∈ solenoidalFields
  deriv : ∀ m t, t ∈ Icc (0:ℝ) T →
    HasDerivAt (fun s => realize m (u s)) (rhs m ν (u t) (F t)) t

variable {ν T : ℝ} {u v F : ℝ → SmoothField}

theorem Motion.cont (hu : Motion ν T u F) (m : ℕ) :
    ContinuousOn (fun t => realize m (u t)) (Icc (0:ℝ) T) :=
  fun t ht => (hu.deriv m t ht).continuousAt.continuousWithinAt

theorem Motion.unique (hu : Motion ν T u F) (hv : Motion ν T v F) (hν : 0 ≤ ν)
    (h : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  intro t ht
  obtain ⟨D,hD⟩ := PhysicalTrajectoryUniqueness.exists_derivativeBound_of_continuous_H3 v (hv.cont 3)
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi : Ioo (0:ℝ) t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans hs
  have he := curve_energy_le (δ := 0) hν ht.1 (le_max_right D 0) u v F F ∅
    ((hu.cont 0).mono hs) ((hv.cont 0).mono hs)
    (fun s h _ => hu.sol s (hi h)) (fun s h _ => hv.sol s (hi h))
    (fun s h _ => hu.deriv 0 s (hi h)) (fun s h _ => hv.deriv 0 s (hi h))
    (fun s h _ => (hD s (hi h)).trans (le_max_left _ _))
    (fun s _ _ => by rw [sub_self,map_zero]; exact le_of_eq norm_zero)
  have hz : differenceEnergy u v 0 = 0 := by simp [differenceEnergy,h]
  rw [hz] at he
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero,mul_zero] at he
  apply RealSmoothSobolev.realize_injective 0
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

theorem Motion.shift (hu : Motion ν T u F) (p : FourierInteraction.Plane)
    (hF : ∀ t ∈ Icc (0:ℝ) T, translate p (F t) = F t) :
    Motion ν T (fun t => translate p (u t)) F := by
  refine ⟨fun t ht => ForcedGeometry.translated_solenoidal p (hu.sol t ht),?_⟩
  intro m t ht
  have h := operator_hasDerivAt m p (hu.deriv m t ht)
  simp only [rhs,map_sub,ContinuousLinearMap.map_smul_of_tower,operator_projection,operator_realize,
    operator_viscousSobolev,operator_selfConvection,hF t ht] at h
  exact h

theorem Motion.symmetric (hu : Motion ν T u F) (hν : 0 ≤ ν) (p : FourierInteraction.Plane)
    (h0 : translate p (u 0) = u 0) (hF : ∀ t ∈ Icc (0:ℝ) T, translate p (F t) = F t) :
    ∀ t ∈ Icc (0:ℝ) T, translate p (u t) = u t :=
  fun _ ht => (hu.shift p hF).unique hu hν h0 ht

end Planar.FourierControl
