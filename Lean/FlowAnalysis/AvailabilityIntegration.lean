module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Availability
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Bochner integration of available increments

The available directions were proved in `Availability.lean` to form a closed
real submodule for the explicitly abstract `Reachability` structure.  This
module proves that actual Banach-valued Bochner integrals of almost-everywhere
available directions remain available.  Integrability and completeness are
explicit hypotheses, and the measure need not be finite or normalized.

In this pinned Mathlib version, `Convex.integral_mem` is stated for probability
measures.  The general closed-submodule result below instead uses the actual
continuous quotient map: it vanishes on the integrand, commutes with the
Bochner integral, and has precisely the given submodule as its kernel.  Closedness
gives a normed quotient, and completeness gives a Banach quotient.

Weighted integrals and their norm limits are then direct consequences.  No
Navier--Stokes realization of the abstract reachability relation is supplied.
-/

open MeasureTheory Filter
open scoped Topology

namespace FlowAnalysis
namespace AvailabilityIntegration

variable {A V : Type*} [MeasurableSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure A}

/-- Bochner integrals of almost-everywhere submodule-valued functions lie in
the same closed submodule. The proof works for an arbitrary measure. -/
theorem integral_mem_closed_submodule [CompleteSpace V] (P : Submodule ℝ V)
    (hclosed : IsClosed (P : Set V)) {f : A → V}
    (hf : Integrable f μ) (hmem : ∀ᵐ x ∂μ, f x ∈ P) :
    (∫ x, f x ∂μ) ∈ P := by
  let : IsClosed (P : Set V) := hclosed
  let q : V →L[ℝ] V ⧸ P := P.mkQ.mkContinuous 1 (fun v => by
    simpa only [one_mul, Submodule.mkQ_apply] using
      Submodule.Quotient.norm_mk_le P v)
  have hq : ∀ᵐ x ∂μ, q (f x) = 0 := by
    filter_upwards [hmem] with x hx
    change (Submodule.Quotient.mk (f x) : V ⧸ P) = 0
    exact (Submodule.Quotient.mk_eq_zero P).mpr hx
  have hz : q (∫ x, f x ∂μ) = 0 := by
    rw [← q.integral_comp_comm hf, integral_congr_ae hq, integral_zero]
  exact (Submodule.Quotient.mk_eq_zero P).mp hz

end AvailabilityIntegration

namespace Reachability

variable {A V : Type*} [MeasurableSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure A}
  (S : Reachability V)

omit [MeasurableSpace A] in
/-- The actual submodule constructed from reachability is closed in the norm
topology; this is the availability-closure theorem. -/
theorem isClosed_availableSubmodule : IsClosed (S.availableSubmodule : Set V) :=
  S.isClosed_available

/-- An actual Bochner integral of available increments is available. -/
theorem available_integral [CompleteSpace V] {f : A → V}
    (hf : Integrable f μ) (havailable : ∀ᵐ x ∂μ, S.Available (f x)) :
    S.Available (∫ x, f x ∂μ) := by
  exact AvailabilityIntegration.integral_mem_closed_submodule S.availableSubmodule
    S.isClosed_availableSubmodule hf havailable

/-- Arbitrary signed scalar weights preserve availability whenever the
weighted function is Bochner integrable. -/
theorem available_integral_smul [CompleteSpace V] {a : A → ℝ} {f : A → V}
    (hf : Integrable (fun x => a x • f x) μ)
    (havailable : ∀ᵐ x ∂μ, S.Available (f x)) :
    S.Available (∫ x, a x • f x ∂μ) := by
  apply S.available_integral hf
  filter_upwards [havailable] with x hx
  exact S.available_smul hx (a x)

/-- For a bounded measurable weight, the needed weighted integrability is
proved from the integral-of-norm domination rather than assumed. -/
theorem available_integral_bounded_smul [CompleteSpace V]
    {a : A → ℝ} {f : A → V} {C : ℝ}
    (ha : AEStronglyMeasurable a μ) (hbound : ∀ᵐ x ∂μ, ‖a x‖ ≤ C)
    (hf : Integrable f μ) (havailable : ∀ᵐ x ∂μ, S.Available (f x)) :
    S.Available (∫ x, a x • f x ∂μ) := by
  have hint : Integrable (fun x => a x • f x) μ := by
    apply (hf.norm.const_mul C).mono' (ha.fun_smul hf.aestronglyMeasurable)
    filter_upwards [hbound] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact S.available_integral_smul hint havailable

omit [MeasurableSpace A] in
/-- Norm-topology limits of eventually available directions remain
available. A nontrivial filter is essential for this implication. -/
theorem available_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {f : ι → V} {v : V} (hf : Tendsto f l (𝓝 v))
    (havailable : ∀ᶠ i in l, S.Available (f i)) : S.Available v :=
  S.isClosed_available.mem_of_tendsto hf havailable

/-- In particular, norm limits of Bochner integrals of almost-everywhere
available directions are themselves available. -/
theorem available_of_tendsto_integrals [CompleteSpace V]
    {ι : Type*} {l : Filter ι} [NeBot l] {f : ι → A → V} {v : V}
    (hf : ∀ i, Integrable (f i) μ)
    (havailable : ∀ i, ∀ᵐ x ∂μ, S.Available (f i x))
    (hlim : Tendsto (fun i => ∫ x, f i x ∂μ) l (𝓝 v)) : S.Available v := by
  exact S.available_of_tendsto hlim
    (Eventually.of_forall fun i => S.available_integral (hf i) (havailable i))

/-- The corresponding closure statement for signed weighted integrals. -/
theorem available_of_tendsto_weighted_integrals [CompleteSpace V]
    {ι : Type*} {l : Filter ι} [NeBot l]
    {a : ι → A → ℝ} {f : ι → A → V} {v : V}
    (hf : ∀ i, Integrable (fun x => a i x • f i x) μ)
    (havailable : ∀ i, ∀ᵐ x ∂μ, S.Available (f i x))
    (hlim : Tendsto (fun i => ∫ x, a i x • f i x ∂μ) l (𝓝 v)) :
    S.Available v := by
  exact S.available_of_tendsto hlim
    (Eventually.of_forall fun i => S.available_integral_smul (hf i) (havailable i))

end Reachability
end FlowAnalysis
