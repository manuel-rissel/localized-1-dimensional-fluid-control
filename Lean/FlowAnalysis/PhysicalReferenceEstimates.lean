module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalForcedReference
public import FlowAnalysis.PhysicalFreeStability
public import FlowAnalysis.PhysicalSplittingDefect

@[expose] public section

/-!
# Uniform local splitting estimates for a fixed actual physical reference

The constants and positive step threshold are constructed from compact-time
bounds of the fixed reference and force. Nearby initial states need only be
close at the desired derivative-energy order; no higher norm of those
perturbations is assumed bounded. Both the free stability estimate and the
quadratic local defect are conclusions of the actual physical equations.

The derivative-energy norm is used for stability with prefactor one. The
Fourier-to-energy comparison is applied to the local defect only, where it
merely enlarges a fixed coefficient. It is never multiplied once per step
in the stability estimate.
-/

noncomputable section

namespace FlowAnalysis.PhysicalReferenceEstimates

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalForcedReference DerivativeEnergyNorm

abbrev Plane := ℝ × ℝ

/-- A record of the analytic estimates proved in this module. It is not an
additional hypothesis of the final physical splitting/replacement theorem. -/
structure LocalEstimates {ν T : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (v : Reference ν T) where
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  horizon : ℝ
  horizon_pos : 0 < horizon
  stability : ∀ {δ : ℝ}, 0 < δ → δ ≤ horizon → ∀ t ∈ Icc (0 : ℝ) T,
    ∀ u : SmoothField, (∀ p, divergence (u : Plane → Plane) p = 0) →
      energyNorm m (realize m (u - v.state t)) ≤ 1 →
      energyNorm m (realize m (D.curve u δ) - realize m (D.curve (v.state t) δ)) ≤
        Real.exp (constant * δ) * energyNorm m (realize m u - realize m (v.state t))
  defect : ∀ {δ : ℝ}, 0 < δ → δ ≤ horizon → ∀ t ∈ Icc (0 : ℝ) T,
    t + δ ≤ T →
      energyNorm m (realize m (D.curve (v.state t) δ) +
        δ • projection (m : ℝ) (realize m (field v.force t)) -
        realize m (v.state (t + δ))) ≤ constant * δ ^ 2

/-- Actual equations and input-force smoothness supply one set of local
constants for every window and every nearby physical initial state. No
local defect, stability bound, or neighborhood conclusion is assumed. -/
theorem exists_local_estimates {ν T : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν) (v : Reference ν T) :
    Nonempty (LocalEstimates D m v) := by
  obtain ⟨M, hM, hvM⟩ := v.exists_state_bound (m + 4)
  obtain ⟨F, hF, hfF⟩ := exists_physical_force_bound v.force (m + 2) T
  obtain ⟨L, hL, hflip⟩ := exists_physical_force_lipschitz v.force m T
  let K := PhysicalSplittingDefect.defectConstant m ν M F L
  let C := max (PhysicalFreeStability.rate m M) (comparisonConstant m * K)
  let H := min (PhysicalFreeStability.timeThreshold m M)
    (PhysicalSplittingDefect.stepThreshold m M)
  have hC : 0 ≤ C := (PhysicalFreeStability.rate_nonneg m M).trans (le_max_left _ _)
  have hH : 0 < H := lt_min (PhysicalFreeStability.timeThreshold_pos m M)
    (PhysicalSplittingDefect.stepThreshold_pos m M)
  refine ⟨{
    constant := C
    constant_nonneg := hC
    horizon := H
    horizon_pos := hH
    stability := ?_
    defect := ?_ }⟩
  · intro δ hδ hsmall t ht u hu hnear
    have hs : δ ≤ PhysicalFreeStability.timeThreshold m M :=
      hsmall.trans (min_le_left _ _)
    have hreference : ‖realize (m + 3) (v.state t)‖ ≤ M :=
      (PhysicalFreeBounds.realize_norm_mono (by omega) (v.state t)).trans (hvM t ht)
    have h := PhysicalFreeStability.endpoint_energy_stability D m hm hν hM hδ hs
      u (v.state t) hu (v.divergence t ht) hreference hnear
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (energyNorm_nonneg m _)
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
  · intro δ hδ hsmall t ht hend
    have hs : δ ≤ PhysicalSplittingDefect.stepThreshold m M :=
      hsmall.trans (min_le_right _ _)
    have hwindow : ∀ s ∈ Icc t (t + δ), s ∈ Icc (0 : ℝ) T := by
      intro s hs
      exact ⟨ht.1.trans hs.1, hs.2.trans hend⟩
    have hd := PhysicalSplittingDefect.window_defect_le D m hν hM hF hL hδ hs
      v.state (field v.force) (v.divergence t ht)
      (fun s hs => v.hasDerivAt m s (hwindow s hs))
      (fun s hs => v.hasDerivAt (m + 2) s (hwindow s hs))
      (fun s hs => hvM s (hwindow s hs))
      (fun s hs => hfF s (hwindow s hs))
      (fun s hs => by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hs.1)] using
          hflip t ht s (hwindow s hs))
    change ‖realize m (D.curve (v.state t) δ) +
      δ • projection (m : ℝ) (realize m (field v.force t)) -
      realize m (v.state (t + δ))‖ ≤ K * δ ^ 2 at hd
    calc
      _ ≤ comparisonConstant m * ‖realize m (D.curve (v.state t) δ) +
          δ • projection (m : ℝ) (realize m (field v.force t)) -
          realize m (v.state (t + δ))‖ := energyNorm_le m _
      _ ≤ comparisonConstant m * (K * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hd (comparisonConstant_nonneg m)
      _ = (comparisonConstant m * K) * δ ^ 2 := by ring
      _ ≤ C * δ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg δ)

end FlowAnalysis.PhysicalReferenceEstimates
