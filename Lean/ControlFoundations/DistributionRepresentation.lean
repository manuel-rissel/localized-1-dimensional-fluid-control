module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionAction
public import FlowAnalysis.PhysicalTrajectoryUniqueness
public import FlowAnalysis.PhysicalFreeBounds

/-!
# Representation of finite-order periodic scalar distributions

The embedding H^(k+2) into C^k controls D applied to the curl of any
smooth velocity by the H^(k+3) velocity norm. Extending this functional
and evaluating on the Biot–Savart field recovers D on all nonconstant
modes. The remaining mode is D(1) times the spatial mean.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionAction

open FlowAnalysis RealSmoothSobolev TorusSobolev
open AdjointScalar DistributionScalarGroup PlaneTensorCoordinates
open SobolevProduct SobolevLens DerivativeEnergyCancellation CoreTransportSobolev

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

private theorem coordinate_bound (u : SmoothField) (j : ℕ)
    (a : Fin j → Fin 2) (x : Plane) :
    ‖iteratedFDeriv ℝ j (u : Plane → Plane) x
      (fun i => Module.Basis.finTwoProd ℝ (a i))‖ ≤
      (embeddingConstant * (2 * Real.pi) ^ j) * ‖realize (2+j) u‖ := by
  rw [iteratedFDeriv_coordinate_eq_word (V := Plane) j (u : Plane → Plane) (smooth u) a x,
    directionalWord_eq_planarWord u (smooth u),mul_assoc]
  apply (PhysicalTrajectoryUniqueness.physical_norm_le_H2 _
    (planarWord_contDiff u (smooth u) _) (planarWord_periodic u (periodic u) _) x).trans
  apply mul_le_mul_of_nonneg_left _ embeddingConstant_nonneg
  have hn := SobolevScale.norm_vectorDerivativeWord_le 2
    (ofPeriodicPlanar u (smooth u) (periodic u)) (reversedCoordinates a)
  rw [ofPeriodicPlanar_planarWord u (smooth u) (periodic u),reversedCoordinates_length] at hn
  exact hn

theorem derivative_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothField) (x : Plane),
      ‖iteratedFDeriv ℝ j (u : Plane → Plane) x‖ ≤ C * ‖realize (2+j) u‖ := by
  obtain ⟨B,hB,h⟩ := exists_norm_le_coordinate_sum (V := Plane) j
  have hE := embeddingConstant_nonneg
  refine ⟨B * (Fintype.card (Fin j → Fin 2) : ℝ) *
    (embeddingConstant * (2 * Real.pi) ^ j), by positivity, ?_⟩
  intro u x
  refine (h (iteratedFDeriv ℝ j (u : Plane → Plane) x)).trans ?_
  rw [mul_assoc B,mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  refine (Finset.sum_le_sum (s := Finset.univ) (fun a _ => coordinate_bound u j a x)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [mul_assoc]

theorem curl_test_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothField,
      TestBound k (curl u) (C * ‖realize (k+3) u‖) := by
  choose C hC h using derivative_bound
  refine ⟨(∑ j ∈ Finset.range (k+1), C j) * (4 * Real.pi),
    mul_nonneg (Finset.sum_nonneg (fun j _ => hC j)) (by positivity), ?_⟩
  intro u j hj x _
  rw [← derivative_norm,encode_curl,mul_assoc]
  refine (h j (RealCurl.smoothOperator u) x).trans ?_
  exact mul_le_mul
    (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    ((PhysicalFreeBounds.realize_norm_mono (show 2+j ≤ k+2 by omega) _).trans
      (RealCurl.smoothOperator_norm_le (k+2) u))
    (norm_nonneg _) (Finset.sum_nonneg fun i _ => hC i)

/-- The pullback along curl extends continuously to H^(k+3). -/
theorem curl_extension (k : ℕ) (D : scalars →ₗ[ℝ] ℝ) (hD : OrderAtMost k D) :
    ∃ L : Sobolev ((k+3:ℕ):ℝ) →L[ℝ] ℝ, ∀ u : SmoothField,
      L (realize (k+3) u) = D (curl u) := by
  obtain ⟨B,hB,h⟩ := hD
  obtain ⟨C,hC,hc⟩ := curl_test_bound k
  let R := (D.comp curl).comp (smoothEquiv (k+3)).symm.toLinearMap
  have hR (x : smoothImage (k+3)) : ‖R x‖ ≤ (B*C) * ‖x‖ := by
    let u := (smoothEquiv (k+3)).symm x
    have hx : realize (k+3) u = x.val :=
      congrArg Subtype.val ((smoothEquiv (k+3)).apply_symm_apply x)
    have h' := h (curl u) _ (mul_nonneg hC (norm_nonneg _)) (hc u)
    rw [hx,← mul_assoc] at h'
    exact h'
  obtain ⟨L,hL,_⟩ := exists_extension_norm_eq (smoothImage (k+3)) (R.mkContinuous (B*C) hR)
  refine ⟨L,fun u => ?_⟩
  have hl := hL (smoothEquiv (k+3) u)
  change L (realize (k+3) u) = D (curl ((smoothEquiv (k+3)).symm (smoothEquiv (k+3) u))) at hl
  rwa [LinearEquiv.symm_apply_apply] at hl

/-- Recover any distribution on scalar tests, including its constant mode. -/
theorem representation (k : ℕ) (D : scalars →ₗ[ℝ] ℝ) (hD : OrderAtMost k D) :
    ∃ L : Sobolev ((k+3:ℕ):ℝ) →L[ℝ] ℝ, ∀ q : scalars,
      D q = psi (k+3) L q + D (constant 1) * mean q := by
  obtain ⟨L,hL⟩ := curl_extension k D hD
  refine ⟨L,fun q => ?_⟩
  have hc : curl (velocity q) = q - constant (mean q) := by
    apply Subtype.ext
    funext x
    exact curl_velocity q x
  have hm : constant (mean q) = mean q • constant 1 := by
    rw [← map_smul,smul_eq_mul,mul_one]
  change D q = L (realize (k+3) (velocity q)) + D (constant 1) * mean q
  rw [hL,hc,hm,map_sub,map_smul,smul_eq_mul,mul_comm (mean q),sub_add_cancel]

end ControlFoundations.DistributionAction
