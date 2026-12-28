module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Momentum and the localized mean correction

This file verifies functional-analytic and integral statements used in the
mean argument.  The integral is Mathlib's Bochner integral; the
continuous linear maps and metric closure are the actual Mathlib objects.

It does **not** define Navier--Stokes solutions or prove the PDE momentum-balance
identity.  `momentum_eq_of_approximation` applies only after such a balance law
has been established for the endpoints in question.  Likewise, the general
linear right-inverse lemmas do not construct a Leray projector or a bump function.
The normalized-bump identities below verify the Bochner-integral step under
explicit, non-vacuous integrability and normalization hypotheses.
-/

open MeasureTheory

namespace FlowAnalysis
namespace Mean

section ContinuousMomentum

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous linear momentum functional has closed fibers. -/
theorem momentum_fiber_closed (I : E →L[ℝ] F) (m : F) :
    IsClosed {u : E | I u = m} :=
  isClosed_eq I.continuous continuous_const

/-- The quantitative estimate underlying continuity of total momentum. -/
theorem momentum_difference_bound (I : E →L[ℝ] F) (u v : E) :
    ‖I u - I v‖ ≤ ‖I‖ * ‖u - v‖ := by
  simpa only [map_sub] using I.le_opNorm (u - v)

/-- Approximation by states in a single momentum fiber cannot change momentum.
The hypothesis concerns actual metric approximation, not formal reachability. -/
theorem momentum_eq_of_approximation (I : E →L[ℝ] F) (u v : E)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ w : E, I w = I u ∧ dist w v < ε) :
    I v = I u := by
  have hv : v ∈ closure {w : E | I w = I u} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, hw, hdist⟩ := happrox ε hε
    exact ⟨w, hw, by simpa only [dist_comm] using hdist⟩
  rw [(momentum_fiber_closed I (I u)).closure_eq] at hv
  exact hv

/-- Removing a chosen linear representative of the momentum leaves zero
momentum.  The assumption is a genuine right-inverse property. -/
theorem right_inverse_zero_momentum (I : E →L[ℝ] F) (L : F →L[ℝ] E)
    (hL : ∀ m : F, I (L m) = m) (u : E) :
    I (u - L (I u)) = 0 := by
  rw [map_sub, hL, sub_self]

/-- The zero-momentum part and its mean representative reconstruct the state. -/
theorem right_inverse_decomposition (I : E →L[ℝ] F) (L : F →L[ℝ] E)
    (u : E) : u = (u - L (I u)) + L (I u) := by
  rw [sub_add_cancel]

/-- An additional linear projection preserving momentum preserves the
zero-momentum property of the corrected state. -/
theorem projected_zero_momentum (I : E →L[ℝ] F) (L : F →L[ℝ] E)
    (P : E →L[ℝ] E) (hL : ∀ m : F, I (L m) = m)
    (hP : ∀ u : E, I (P u) = I u) (u : E) :
    I (P (u - L (I u))) = 0 := by
  rw [hP]
  exact right_inverse_zero_momentum I L hL u

/-- The linear decomposition remains a decomposition after applying a linear
projection.  No superposition of nonlinear solution trajectories is asserted. -/
theorem projected_decomposition (I : E →L[ℝ] F) (L : F →L[ℝ] E)
    (P : E →L[ℝ] E) (u : E) :
    P u = P (u - L (I u)) + P (L (I u)) := by
  rw [map_sub, sub_add_cancel]

end ContinuousMomentum

section BochnerMean

variable {X V : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {μ : Measure X}

/-- A normalized scalar bump carries exactly the prescribed vector integral. -/
theorem normalized_bump_integral (χ : X → ℝ)
    (hχ : (∫ x, χ x ∂μ) = 1) (m : V) :
    (∫ x, χ x • m ∂μ) = m := by
  rw [integral_smul_const, hχ, one_smul]

/-- The localized correction has the prescribed total integral.
Both integrability assumptions are explicit. -/
theorem integral_mean_correction (y : X → V) (χ : X → ℝ)
    (hy : Integrable y μ) (hχint : Integrable χ μ)
    (hχ : (∫ x, χ x ∂μ) = 1) (m : V) :
    (∫ x, y x + χ x • (m - ∫ z, y z ∂μ) ∂μ) = m := by
  rw [integral_add hy (hχint.smul_const _), integral_smul_const, hχ, one_smul]
  simpa only [← add_sub_assoc] using add_sub_cancel_left (∫ x, y x ∂μ) m

omit [CompleteSpace V] in
/-- The correction has integrable values, rather than only a formal integral. -/
theorem mean_correction_integrable (y : X → V) (χ : X → ℝ)
    (hy : Integrable y μ) (hχint : Integrable χ μ) (m : V) :
    Integrable (fun x => y x + χ x • (m - ∫ z, y z ∂μ)) μ :=
  hy.add (hχint.smul_const _)

omit [CompleteSpace V] in
/-- The correction does not modify the field wherever the bump vanishes. -/
theorem mean_correction_eq_outside (y : X → V) (χ : X → ℝ)
    (m : V) (x : X) (hχx : χ x = 0) :
    y x + χ x • (m - ∫ z, y z ∂μ) = y x := by
  simp only [hχx, zero_smul, add_zero]

omit [CompleteSpace V] in
/-- If the original mean is already correct, the correction is identically zero. -/
theorem mean_correction_eq_of_correct_mean (y : X → V) (χ : X → ℝ)
    (m : V) (hy : (∫ z, y z ∂μ) = m) (x : X) :
    y x + χ x • (m - ∫ z, y z ∂μ) = y x := by
  simp only [hy, sub_self, smul_zero, add_zero]

/-- Subtracting the normalized bump component leaves a zero-integral force. -/
theorem integral_zero_mean_part (f : X → V) (χ : X → ℝ)
    (hf : Integrable f μ) (hχint : Integrable χ μ)
    (hχ : (∫ x, χ x ∂μ) = 1) :
    (∫ x, f x - χ x • (∫ z, f z ∂μ) ∂μ) = 0 := by
  rw [integral_sub hf (hχint.smul_const _), integral_smul_const, hχ,
    one_smul, sub_self]

omit [CompleteSpace V] in
/-- The physical force is the sum of its zero-integral part and its bump mean
component, pointwise.  This is an identity for forces, not nonlinear solutions. -/
theorem force_decomposition (f : X → V) (χ : X → ℝ) (x : X) :
    f x = (f x - χ x • (∫ z, f z ∂μ)) + χ x • (∫ z, f z ∂μ) := by
  rw [sub_add_cancel]

/-- The mean-fiber obstruction also applies to the actual Bochner integral as
Mathlib's continuous linear map on L¹, with no extra continuity hypothesis. -/
theorem l1_momentum_eq_of_approximation (u v : X →₁[μ] V)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ w : X →₁[μ] V,
        L1.integral w = L1.integral u ∧ dist w v < ε) :
    L1.integral v = L1.integral u := by
  simp only [L1.integral_eq] at happrox ⊢
  apply momentum_eq_of_approximation (L1.integralCLM : (X →₁[μ] V) →L[ℝ] V) u v
  intro ε hε
  obtain ⟨w, hw, hdist⟩ := happrox ε hε
  exact ⟨w, hw, hdist⟩

end BochnerMean

/-- In two dimensions the vector bump is exactly a linear combination of two
fixed coordinate bumps.  This verifies the two-profile algebra. -/
theorem two_coordinate_bumps (χ a b : ℝ) :
    χ • (a, b) = a • (χ, (0 : ℝ)) + b • ((0 : ℝ), χ) := by
  apply Prod.ext
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, mul_zero, add_zero]
    exact mul_comm χ a
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, zero_add]
    exact mul_comm χ b

end Mean
end FlowAnalysis
