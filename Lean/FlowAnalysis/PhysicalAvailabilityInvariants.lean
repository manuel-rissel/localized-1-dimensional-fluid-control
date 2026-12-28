module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSobolevReality
public import FlowAnalysis.PhysicalControlMomentum

@[expose] public section

/-!
# Reality, solenoidality and momentum of actual available increments

The Fourier Sobolev ambient space permits complex-valued fields. Actual
physical solution endpoints are real, and the actual almost-everywhere
reality condition is closed under Sobolev limits. Availability starting
from zero therefore forces every increment to be real, without assuming
that condition in the availability definition.

For a physical force space of zero mean, the resulting inclusion combines
reality with the already proved Leray fixed-point and momentum invariants.
Only this necessary inclusion is asserted; no converse density or
controllability statement is assumed or proved here.
-/

noncomputable section

namespace FlowAnalysis.PhysicalAvailabilityInvariants

open Set RealSmoothSobolev TorusSobolev TorusReal PhysicalPhaseSpace
open PhysicalControlReachability PhysicalControlMomentum

abbrev Plane := ℝ × ℝ

/-- Actual almost-everywhere reality is closed in the genuine Hm norm. -/
theorem isClosed_real_sobolev (m : ℕ) :
    IsClosed {u : Sobolev (m : ℝ) | IsReal u.val} :=
  RealSobolevReality.isClosed_isReal.preimage
    (TorusSobolev.inclusion (m : ℝ) (Nat.cast_nonneg m)).continuous

theorem isReal_of_mem_smoothStates (m : ℕ) {u : Sobolev (m : ℝ)}
    (hu : u ∈ smoothStates m) : IsReal u.val := by
  obtain ⟨v, _, rfl⟩ := hu
  exact RealSobolevReality.realize_isReal m v

/-- Smooth reachable endpoints approach each available increment by taking
initial state zero and amplitude one. Closedness passes their actual
almost-everywhere real values to that increment. -/
theorem available_isReal_of_smoothStates (m : ℕ)
    (S : Reachability (Sobolev (m : ℝ)))
    (hS : S.smooth ≤ smoothStates m) {h : Sobolev (m : ℝ)}
    (hh : S.Available h) : IsReal h.val := by
  have hc := isClosed_real_sobolev m
  suffices h ∈ closure {u : Sobolev (m : ℝ) | IsReal u.val} by
    simpa only [hc.closure_eq, mem_ofPred_eq] using this
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t, _, _, y, hreach, hclose⟩ :=
    hh 0 S.smooth.zero_mem 1 ε hε 1 (by norm_num)
  refine ⟨y, isReal_of_mem_smoothStates m
    (hS (S.smooth_end S.smooth.zero_mem hreach)), ?_⟩
  simpa only [zero_add, one_smul, dist_eq_norm, norm_sub_rev] using hclose

/-- Reality is a theorem for the actual physical finite-word relation,
independently of whether the allowed forces have zero mean. -/
theorem available_isReal {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField) {h : Sobolev (m : ℝ)}
    (hh : (reachability D m E).Available h) : IsReal h.val :=
  available_isReal_of_smoothStates m (reachability D m E) (by intro u hu; exact hu) hh

/-- Every actually available increment for zero-mean physical forcing is
real, solenoidal in the actual Leray sense, and has zero actual Haar mean. -/
theorem available_invariants {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField)
    (hE : ∀ f ∈ E, PhysicalMean.physicalMean (f : Plane → Plane) = 0)
    {h : Sobolev (m : ℝ)} (hh : (reachability D m E).Available h) :
    IsReal h.val ∧ projection (m : ℝ) h = h ∧ momentum m h = 0 :=
  ⟨available_isReal D m E hh,
    available_projection_eq_self m (reachability D m E) (by intro u hu; exact hu) hh,
    available_momentum_zero D m E hE hh⟩

/-- The full actual available submodule is contained in the physical
real solenoidal mean-zero phase space. This is only the necessary inclusion. -/
theorem availableSubmodule_subset_invariants {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField)
    (hE : ∀ f ∈ E, PhysicalMean.physicalMean (f : Plane → Plane) = 0) :
    ((reachability D m E).availableSubmodule : Set (Sobolev (m : ℝ))) ⊆
      {h : Sobolev (m : ℝ) |
        IsReal h.val ∧ projection (m : ℝ) h = h ∧ momentum m h = 0} := by
  intro h hh
  exact available_invariants D m E hE hh

end FlowAnalysis.PhysicalAvailabilityInvariants
