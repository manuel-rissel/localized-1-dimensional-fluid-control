module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AutonomousVorticityEvolution
public import FlowAnalysis.VorticityInvariants

@[expose] public section

/-!
# Invariants of the constructed characteristic vorticity trajectory

The Peano--Baker solution has constant actual vorticity mean and constant
second scalar L² component. Thus a mean-zero scalar-encoded initial vorticity
retains both constraints. These properties are proved from the actual
coefficient and the genuine derivative of the constructed solution.
-/

noncomputable section

namespace FlowAnalysis.AutonomousVorticityInvariants

open Set RealSmoothSobolev AutonomousVorticityEvolution VorticityInvariants

abbrev Plane := ℝ × ℝ

theorem constantField_divergence (c : Plane) (x : Plane) :
    PhysicalStress.divergence (constantField c : Plane → Plane) x = 0 := by
  simp [constantField, PhysicalStress.divergence, PhysicalStress.directional]

/-- The actual first coefficient has zero Haar mean for every state. -/
theorem rawCoefficient_mean_zero (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (t : ℝ) (q : State m) :
    meanCLM m (rawCoefficient U hdiv m t q).1 = 0 := by
  rw [rawCoefficient_apply]
  change meanCLM m (-transport U hdiv m t (LinearizedVorticityCoupling.operator U m
    (RealBiotSavart.sameOrder m (transport U hdiv m (-t) q.1) + constant m q.2))) = 0
  rw [ContinuousLinearMap.map_neg (meanCLM m), transport,
    meanCLM_pullback (background U) hdiv m t, constant_apply,
    meanCLM_coupling_biot_add_smooth U (constantField q.2) m
      (constantField_divergence q.2), neg_zero]

/-- The whole second scalar L² coordinate of the vorticity derivative vanishes. -/
theorem rawCoefficient_second_zero (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (t : ℝ) (q : State m) :
    secondCLM m (rawCoefficient U hdiv m t q).1 = 0 := by
  rw [rawCoefficient_apply]
  change secondCLM m (-transport U hdiv m t _) = 0
  rw [ContinuousLinearMap.map_neg (secondCLM m), transport,
    secondCLM_pullback_coupling (background U) hdiv U m t, neg_zero]

theorem coefficient_mean_zero (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (t : ℝ) (q : State m) :
    meanCLM m (coefficient U hdiv m t q).1 = 0 :=
  rawCoefficient_mean_zero U hdiv m (BoundedIdentityClock.clock t) q

theorem coefficient_second_zero (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (t : ℝ) (q : State m) :
    secondCLM m (coefficient U hdiv m t q).1 = 0 :=
  rawCoefficient_second_zero U hdiv m (BoundedIdentityClock.clock t) q

/-- The actual scalar mean is conserved for every supplied initial state. -/
theorem lagrangian_mean (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) (t : ℝ) :
    meanCLM m (lagrangian U hdiv m w₀ c t) = meanCLM m w₀ := by
  have hd (r : ℝ) : HasDerivAt
      (fun s => meanCLM m (lagrangian U hdiv m w₀ c s)) 0 r := by
    have h := (meanCLM m).hasFDerivAt.comp_hasDerivAt r
      (state_hasDerivAt U hdiv m w₀ c r).fst
    rw [coefficient_mean_zero] at h
    exact h
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  simpa only [lagrangian_initial] using he

/-- Scalar encoding is conserved as an identity of whole L² functions. -/
theorem lagrangian_second (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) (t : ℝ) :
    secondCLM m (lagrangian U hdiv m w₀ c t) = secondCLM m w₀ := by
  have hd (r : ℝ) : HasDerivAt
      (fun s => secondCLM m (lagrangian U hdiv m w₀ c s)) 0 r := by
    have h := (secondCLM m).hasFDerivAt.comp_hasDerivAt r
      (state_hasDerivAt U hdiv m w₀ c r).fst
    rw [coefficient_second_zero] at h
    exact h
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  simpa only [lagrangian_initial] using he

theorem lagrangian_mean_zero (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) (hmean : meanCLM m w₀ = 0) (t : ℝ) :
    meanCLM m (lagrangian U hdiv m w₀ c t) = 0 := by
  rw [lagrangian_mean, hmean]

theorem lagrangian_scalar (U : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (U : Plane → Plane) x = 0)
    (m : ℕ) (w₀ : Space m) (c : Plane) (hscalar : secondCLM m w₀ = 0) (t : ℝ) :
    secondCLM m (lagrangian U hdiv m w₀ c t) = 0 := by
  rw [lagrangian_second, hscalar]

end FlowAnalysis.AutonomousVorticityInvariants
