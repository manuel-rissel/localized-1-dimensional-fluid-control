module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalControlReachability
public import FlowAnalysis.PhysicalMean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Actual momentum balance for finite physical control words

The momentum map is the genuine torus Haar mean. The spatial mean of the
actual viscosity and convection terms vanishes, while the full Leray
projection preserves the mean of the physical force. Applying the bounded
mean map to an actual arc equation and the fundamental theorem of calculus
therefore proves momentum balance, including the two endpoints where no
time derivative is assumed. Conservation under zero-mean forcing extends
to finite physical concatenations by induction and implies the actual
available-increment obstruction.
-/

noncomputable section

namespace FlowAnalysis.PhysicalControlMomentum

open Set MeasureTheory RealSmoothSobolev PhysicalStress PhysicalMean
open TorusSobolev TorusFourier FourierLeray PhysicalQuadratic ViscousProfiles
open PhysicalControlReachability GlobalBackgroundEvolution

abbrev Plane := ℝ × ℝ

/-- The actual Haar mean, represented in the existing complex coefficient
space; real physical inputs have their actual real component means. -/
def momentum (m : ℕ) : Sobolev (m : ℝ) →L[ℝ] Coefficient := meanCLM (m : ℝ)

@[simp] theorem momentum_apply (m : ℕ) (u : Sobolev (m : ℝ)) :
    momentum m u = mean u.val := rfl

theorem momentum_realize_zero_iff (m : ℕ) (v : SmoothField) :
    momentum m (realize m v) = 0 ↔ physicalMean (v : Plane → Plane) = 0 :=
  (physicalMean_zero_iff m v (smooth v) (periodic v)).symm

theorem physicalMean_eq_of_momentum_eq (m : ℕ) (u v : SmoothField)
    (h : momentum m (realize m u) = momentum m (realize m v)) :
    physicalMean (u : Plane → Plane) = physicalMean (v : Plane → Plane) := by
  have hz : momentum m (realize m (u - v)) = 0 := by
    rw [map_sub, map_sub, h, sub_self]
  have hp := (momentum_realize_zero_iff m (u - v)).mp hz
  change physicalMean (fun p => (u : Plane → Plane) p - (v : Plane → Plane) p) = 0 at hp
  rw [physicalMean_sub u v (smooth u).continuous (smooth v).continuous] at hp
  exact sub_eq_zero.mp hp

theorem momentum_projection (m : ℕ) (u : Sobolev (m : ℝ)) :
    momentum m (projection (m : ℝ) u) = momentum m u := projection_mean (m : ℝ) u

theorem momentum_viscous (m : ℕ) (u : SmoothField) :
    momentum m (viscousSobolev m u (smooth u) (periodic u)) = 0 :=
  ActuatorMean.viscousSobolev_mean_zero m u (smooth u) (periodic u)

theorem momentum_selfConvection (m : ℕ) (u : SmoothField)
    (hdiv : ∀ p, divergence (u : Plane → Plane) p = 0) :
    momentum m (selfConvection m u (smooth u) (periodic u)) = 0 :=
  GlobalBackgroundForces.selfConvection_mean_zero m u (smooth u) (periodic u) hdiv

/-- Taking the mean of the actual NS right-hand side leaves exactly the
mean of the physical force, before projection. -/
theorem momentum_rhs (m : ℕ) (ν : ℝ) (u f : SmoothField)
    (hdiv : ∀ p, divergence (u : Plane → Plane) p = 0) :
    momentum m (PhysicalControlReachability.rhs m ν u f) = momentum m (realize m f) := by
  rw [PhysicalControlReachability.rhs, map_sub, map_sub, map_smul,
    momentum_projection, momentum_viscous, smul_zero, sub_zero,
    momentum_selfConvection m u hdiv, sub_zero]

/-- An actual controlled arc has the expected momentum derivative in the
open interval, with no time differentiability required at a switch. -/
theorem arc_hasDerivAt_momentum {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (a : Arc m ν E T x y)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => momentum m (realize m (a.state s)))
      (momentum m (realize m (a.force t))) t := by
  have h := (momentum m).hasFDerivAt.comp_hasDerivAt t (a.equation t ht)
  simpa only [Function.comp_def, momentum_rhs m ν (a.state t) (a.force t)
    (a.state_divergence t ⟨ht.1.le, ht.2.le⟩)] using h

/-- The actual endpoint momentum difference is the time integral of the
actual physical force mean. Continuity supplies force integrability. -/
theorem arc_momentum_balance {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (a : Arc m ν E T x y) :
    momentum m y - momentum m x =
      ∫ t in (0 : ℝ)..T, momentum m (realize m (a.force t)) := by
  have hc := (momentum m).continuous.comp_continuousOn a.state_continuous
  have hf := (momentum m).continuous.comp_continuousOn a.force_continuous
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a.duration_nonneg hc
    (fun t ht => arc_hasDerivAt_momentum a ht)
    (hf.intervalIntegrable_of_Icc a.duration_nonneg)
  simpa only [Function.comp_def, a.initial, a.terminal] using h.symm

/-- Zero mean of every allowed physical force implies exact conservation
for each actual forward arc, including zero-length arcs. -/
theorem arc_momentum_conserved {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (a : Arc m ν E T x y)
    (hE : ∀ f ∈ E, physicalMean (f : Plane → Plane) = 0) :
    momentum m y = momentum m x := by
  have h := arc_momentum_balance a
  have hint : (∫ t in (0 : ℝ)..T, momentum m (realize m (a.force t))) = 0 := by
    calc
      _ = ∫ _t in (0 : ℝ)..T, (0 : Coefficient) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) T := by
          simpa only [uIcc_of_le a.duration_nonneg] using ht
        exact (momentum_realize_zero_iff m _).mpr (hE _ (a.force_mem t ht'))
      _ = 0 := intervalIntegral.integral_zero
  rw [hint] at h
  exact sub_eq_zero.mp h

theorem arc_physicalMean_conserved {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (a : Arc m ν E T x y)
    (hE : ∀ f ∈ E, physicalMean (f : Plane → Plane) = 0) :
    physicalMean (a.state T : Plane → Plane) = physicalMean (a.state 0 : Plane → Plane) := by
  apply physicalMean_eq_of_momentum_eq m
  simpa only [a.initial, a.terminal] using arc_momentum_conserved a hE

/-- Conservation survives an actual finite concatenation of physical arcs. -/
theorem reaches_momentum_conserved {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (h : Reaches m ν E T x y)
    (hE : ∀ f ∈ E, physicalMean (f : Plane → Plane) = 0) :
    momentum m y = momentum m x := by
  induction h with
  | refl => rfl
  | appendArc _ ha ih => exact (arc_momentum_conserved ha.some hE).trans ih

/-- Every available increment has zero Haar mean, by momentum conservation
for the physical reachability relation. -/
theorem available_momentum_zero {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (E : Submodule ℝ SmoothField)
    (hE : ∀ f ∈ E, physicalMean (f : Plane → Plane) = 0)
    {h : Sobolev (m : ℝ)} (hh : (reachability D m E).Available h) :
    momentum m h = 0 :=
  Reachability.available_momentum_zero (reachability D m E) (momentum m)
    (fun hr => reaches_momentum_conserved hr hE) hh

theorem availableSubmodule_le_momentumKernel {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField)
    (hE : ∀ f ∈ E, physicalMean (f : Plane → Plane) = 0) :
    (reachability D m E).availableSubmodule ≤ LinearMap.ker (momentum m).toLinearMap := by
  intro h hh
  exact available_momentum_zero D m E hE hh

/-- The obstruction also holds for the literal physical mean of every
smooth physical direction whose realization is available. -/
theorem available_physicalMean_zero {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField)
    (hE : ∀ f ∈ E, physicalMean (f : Plane → Plane) = 0)
    (h : SmoothField) (hh : (reachability D m E).Available (realize m h)) :
    physicalMean (h : Plane → Plane) = 0 :=
  (momentum_realize_zero_iff m h).mp (available_momentum_zero D m E hE hh)

end FlowAnalysis.PhysicalControlMomentum
