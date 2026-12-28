module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DirectPhysicalAvailability
public import FlowAnalysis.PhysicalControlMomentum

@[expose] public section

/-!
# Actual mean adjustment by a fixed physical forcing

The standard constant-force trajectory is an actual controlled arc whenever
its literal physical force belongs to the prescribed actuator space. Its
mean is determined exactly by the proved momentum balance: the initial
physical mean plus elapsed time times the physical force mean.

This statement uses the actual forced solution and the checked conservation
calculation. It does not assume a mean-changing control conclusion.
-/

noncomputable section

namespace FlowAnalysis.PhysicalConstantForceMean

open Set RealSmoothSobolev TorusSobolev PhysicalStress PhysicalMean
open PhysicalControlReachability PhysicalControlMomentum

abbrev Plane := ℝ × ℝ

/-- The prescribed constant force gives a literal physical controlled arc. -/
def arc {ν : ℝ} (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) (E : Submodule ℝ SmoothField) (v f : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) (hf : f ∈ E)
    {T : ℝ} (hT : 0 ≤ T) :
    Arc m ν E T (realize m v) (realize m (C.curve v f T)) where
  duration_nonneg := hT
  state := C.curve v f
  force := fun _ => f
  state_continuous := fun t ht =>
    (C.hasDerivAt v f hv m t ht.1).continuousAt.continuousWithinAt
  force_continuous := continuousOn_const
  state_divergence := fun t _ => C.divergence v f hv t
  force_mem := fun _ _ => hf
  equation := fun t ht => C.hasDerivAt v f hv m t ht.1.le
  initial := congrArg (realize m) (C.initial v f)
  terminal := rfl

theorem reaches {ν : ℝ} (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) (E : Submodule ℝ SmoothField) (v f : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) (hf : f ∈ E)
    {T : ℝ} (hT : 0 ≤ T) :
    Reaches m ν E T (realize m v) (realize m (C.curve v f T)) :=
  Reaches.of_arc (arc C m E v f hv hf hT)

theorem curve_momentum {ν : ℝ} (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) (v f : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    momentum m (realize m (C.curve v f T)) =
      momentum m (realize m v) + T • momentum m (realize m f) := by
  have h := arc_momentum_balance (arc C m ⊤ v f hv (by trivial) hT)
  change momentum m (realize m (C.curve v f T)) - momentum m (realize m v) =
    ∫ _t in (0 : ℝ)..T, momentum m (realize m f) at h
  simp only [intervalIntegral.integral_const, sub_zero] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

theorem physicalMean_smul (c : ℝ) (v : SmoothField) :
    physicalMean (c • v : SmoothField) = c • physicalMean (v : Plane → Plane) :=
  MeasureTheory.integral_smul c (v : Plane → Plane)

/-- The actual physical mean changes by exactly elapsed time times the
mean of the applied physical force. The viscosity and convection have
zero actual mean by the proved momentum calculation. -/
theorem curve_physicalMean {ν : ℝ} (C : DirectPhysicalAvailability.ConstantForceData ν)
    (v f : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    physicalMean (C.curve v f T : Plane → Plane) =
      physicalMean (v : Plane → Plane) + T • physicalMean (f : Plane → Plane) := by
  have hfield : physicalMean (C.curve v f T : Plane → Plane) =
      physicalMean (v + T • f : SmoothField) := by
    apply physicalMean_eq_of_momentum_eq 0
    rw [map_add, map_smul, map_add, map_smul]
    exact curve_momentum C 0 v f hv hT
  rw [hfield]
  exact (physicalMean_add (v : Plane → Plane) ((T • f : SmoothField) : Plane → Plane)
    (smooth v).continuous (smooth (T • f)).continuous).trans
      (congrArg (fun z : Plane => physicalMean (v : Plane → Plane) + z)
        (physicalMean_smul T f))

end FlowAnalysis.PhysicalConstantForceMean
