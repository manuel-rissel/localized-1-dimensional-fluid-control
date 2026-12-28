module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSmoothSobolev
public import FlowAnalysis.Availability

@[expose] public section

/-!
# The actual smooth solenoidal phase space and available shifts

The smooth state submodule consists of the genuine Sobolev realizations of
actual real smooth periodic divergence-free fields. Physical divergence and
Leray fixedness are identified in both directions. If every reachable smooth
endpoint lies in this phase space, every available increment is Leray-fixed
by closure, even when the increment itself is only a Sobolev element.

These facts discharge the solenoidality condition of an available smooth
shift without building that conclusion into a shifted-limit hypothesis.
-/

noncomputable section

namespace FlowAnalysis.PhysicalPhaseSpace

open Set RealSmoothSobolev PhysicalStress PeriodicStationarity
open TorusSobolev CoreTransportSobolev SmoothHelmholtz

abbrev Plane := ℝ × ℝ

theorem divergence_add (u v : SmoothField) (x : Plane) :
    divergence ((u + v : SmoothField) : Plane → Plane) x =
      divergence (u : Plane → Plane) x + divergence (v : Plane → Plane) x := by
  change divergence (fun y => (u : Plane → Plane) y + (v : Plane → Plane) y) x = _
  simp only [divergence, Prod.fst_add, Prod.snd_add,
    directional_add ((smooth u).differentiable (by simp) x).fst
      ((smooth v).differentiable (by simp) x).fst,
    directional_add ((smooth u).differentiable (by simp) x).snd
      ((smooth v).differentiable (by simp) x).snd]
  ring

theorem divergence_smul (a : ℝ) (v : SmoothField) (x : Plane) :
    divergence ((a • v : SmoothField) : Plane → Plane) x =
      a * divergence (v : Plane → Plane) x := by
  change divergence (fun y => a • (v : Plane → Plane) y) x = _
  simp only [divergence, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    VortexTransport.directional_const_mul (smooth v).fst,
    VortexTransport.directional_const_mul (smooth v).snd]
  ring

/-- Actual smooth periodic solenoidal physical fields form a real submodule. -/
def solenoidalFields : Submodule ℝ SmoothField where
  carrier := {v | ∀ x, divergence (v : Plane → Plane) x = 0}
  zero_mem' := by intro x; simp [divergence, directional]
  add_mem' hu hv := by intro x; rw [divergence_add, hu x, hv x, add_zero]
  smul_mem' a v hv := by intro x; rw [divergence_smul, hv x, mul_zero]

/-- The actual smooth state submodule of the original Sobolev phase space. -/
def smoothStates (m : ℕ) : Submodule ℝ (Sobolev (m : ℝ)) :=
  solenoidalFields.map (realize m)

theorem mem_smoothStates_iff (m : ℕ) (x : Sobolev (m : ℝ)) :
    x ∈ smoothStates m ↔ ∃ v : SmoothField,
      (∀ p, divergence (v : Plane → Plane) p = 0) ∧ realize m v = x := Iff.rfl

theorem realize_mem_smoothStates (m : ℕ) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    realize m v ∈ smoothStates m := ⟨v, hv, rfl⟩

theorem projection_realize (m : ℕ) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    projection (m : ℝ) (realize m v) = realize m v :=
  TorusSolenoidal.projection_ofPeriodicPlanar_of_divergence_zero m v
    (smooth v) (periodic v) hv

theorem projection_eq_self_of_mem_smoothStates (m : ℕ) {x : Sobolev (m : ℝ)}
    (hx : x ∈ smoothStates m) : projection (m : ℝ) x = x := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact projection_realize m v hv

/-- A smooth real field fixed by the actual Sobolev Leray projection is
pointwise divergence-free. The identification uses actual smooth injectivity. -/
theorem divergence_zero_of_projection_realize (m : ℕ) (v : SmoothField)
    (hv : projection (m : ℝ) (realize m v) = realize m v) :
    ∀ x, divergence (v : Plane → Plane) x = 0 := by
  have he : smoothLerayPhysical v (smooth v) (periodic v) = (v : Plane → Plane) := by
    apply CanonicalLinearizedProjection.physical_eq_of_planarSobolev_eq m
      _ _ (smoothLerayPhysical_contDiff _ _ _) (smooth v)
      (smoothLerayPhysical_periodic _ _ _) (periodic v)
    rw [← projection_planarSobolev]
    exact hv
  intro x
  rw [← he]
  exact smoothLerayPhysical_divergence _ _ _ x

theorem projection_realize_iff (m : ℕ) (v : SmoothField) :
    projection (m : ℝ) (realize m v) = realize m v ↔
      ∀ x, divergence (v : Plane → Plane) x = 0 :=
  ⟨divergence_zero_of_projection_realize m v, projection_realize m v⟩

/-- Availability and actual smooth-endpoint solenoidality force the same
closed Fourier constraint on every available increment. -/
theorem available_projection_eq_self (m : ℕ)
    (S : Reachability (Sobolev (m : ℝ)))
    (hS : S.smooth ≤ smoothStates m) {h : Sobolev (m : ℝ)}
    (hh : S.Available h) : projection (m : ℝ) h = h := by
  have hc : IsClosed {x : Sobolev (m : ℝ) | projection (m : ℝ) x = x} :=
    isClosed_eq (projection (m : ℝ)).continuous continuous_id
  suffices h ∈ closure {x : Sobolev (m : ℝ) | projection (m : ℝ) x = x} by
    simpa only [hc.closure_eq, mem_ofPred_eq] using this
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t, _, _, y, hreach, hclose⟩ := hh 0 S.smooth.zero_mem 1 ε hε 1 (by norm_num)
  refine ⟨y, projection_eq_self_of_mem_smoothStates m (hS (S.smooth_end S.smooth.zero_mem hreach)), ?_⟩
  simpa only [zero_add, one_smul, dist_eq_norm, norm_sub_rev] using hclose

theorem available_smooth_divergence_zero (m : ℕ)
    (S : Reachability (Sobolev (m : ℝ)))
    (hS : S.smooth ≤ smoothStates m) (v : SmoothField)
    (hv : S.Available (realize m v)) :
    ∀ x, divergence (v : Plane → Plane) x = 0 :=
  divergence_zero_of_projection_realize m v (available_projection_eq_self m S hS hv)

end FlowAnalysis.PhysicalPhaseSpace
