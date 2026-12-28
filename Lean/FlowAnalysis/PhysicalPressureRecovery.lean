module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealOrderPhysicalTrajectories
public import FlowAnalysis.SmoothHelmholtz
public import FlowAnalysis.NormalizedParametricHelmholtz

@[expose] public section

/-!
# Actual pressure recovery for the controlled physical equation

For smooth physical velocity and force the pressure is the canonical
zero-mean periodic solution associated with transport minus force. The
sign is fixed by the convention that physicalPotential H solves
-Δ physicalPotential H = div H and PH = H + grad physicalPotential H.

The resulting velocity-pressure right-hand side equals the projected
right-hand side in every real Fourier Sobolev order. The physical force
is unchanged. This is an algebraic and elliptic identification for the
actual fields, not a standard solution-existence or uniqueness assertion.
-/

noncomputable section

namespace FlowAnalysis.PhysicalPressureRecovery

open Set MeasureTheory RealSmoothSobolev TorusSobolev SmoothHelmholtz
open RealOrderPhysicalTrajectories PhysicalTranslatedControl PhysicalSobolevLowering

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

def projectedField (v : SmoothField) : SmoothField :=
  ⟨smoothLerayPhysical v (smooth v) (periodic v),
    smoothLerayPhysical_contDiff _ _ _, smoothLerayPhysical_periodic _ _ _⟩

theorem realize_projectedField (m : ℕ) (v : SmoothField) :
    realize m (projectedField v) = projection (m : ℝ) (realize m v) :=
  (projection_planarSobolev m v (smooth v) (periodic v)).symm

theorem realizeReal_projectedField (r : ℝ) (v : SmoothField) :
    realizeReal r (projectedField v) = projection r (realizeReal r v) := by
  have h := congrArg (lower r (Nat.ceil r : ℝ) (Nat.le_ceil r))
    (realize_projectedField (Nat.ceil r) v)
  simpa only [lower_realize, lower_projection] using h

/-- The actual smooth real periodic pressure, with its canonical constant. -/
def pressure (u f : SmoothField) : Plane → ℝ :=
  physicalPotential (transportField u u - f)
    (smooth (transportField u u - f)) (periodic (transportField u u - f))

theorem pressure_contDiff (u f : SmoothField) :
    ContDiff ℝ (⊤ : ℕ∞) (pressure u f) := physicalPotential_contDiff _ _ _

theorem pressure_periodic (u f : SmoothField) (p : Plane) (n : Periodization.Lattice) :
    pressure u f (p + Periodization.shift 1 n) = pressure u f p :=
  physicalPotential_periodic _ _ _ p n

theorem pressure_poisson (u f : SmoothField) (p : Plane) :
    ViscousProfiles.scalarNegativeLaplacian (pressure u f) p =
      PhysicalStress.divergence ((transportField u u - f : SmoothField) : Plane → Plane) p :=
  physicalPotential_equation _ _ _ p

theorem pressure_mean_zero (u f : SmoothField) :
    (∫ q : TorusFourier.Torus,
      ((helmholtzPotential
        (SobolevLens.ofPeriodicPlanar (transportField u u - f)
          (smooth (transportField u u - f)) (periodic (transportField u u - f)))).val q).re)
      = 0 := physicalPotential_mean_zero _ _ _

theorem pressure_realMean_zero (u f : SmoothField) :
    RealPeriodicPoisson.realMean (pressure u f) (pressure_contDiff u f)
      (pressure_periodic u f) = 0 :=
  NormalizedParametricHelmholtz.canonical_physicalPotential_mean_zero _ _ _

def pressureGradient (u f : SmoothField) : SmoothField :=
  projectedField (transportField u u - f) - (transportField u u - f)

theorem pressureGradient_apply (u f : SmoothField) (p : Plane) :
    (pressureGradient u f : Plane → Plane) p =
      PeriodicStationarity.planarGradient (pressure u f) p := by
  change ((transportField u u - f : SmoothField) : Plane → Plane) p + _ -
    ((transportField u u - f : SmoothField) : Plane → Plane) p = _
  exact add_sub_cancel_left _ _

theorem realizeReal_pressureGradient (r : ℝ) (u f : SmoothField) :
    realizeReal r (pressureGradient u f) =
      projection r (realizeReal r (transportField u u) - realizeReal r f) -
        (realizeReal r (transportField u u) - realizeReal r f) := by
  simp only [pressureGradient, map_sub, realizeReal_projectedField]

def velocityPressureRhs (r ν : ℝ) (u f : SmoothField) : Sobolev r :=
  realizeReal r f - ν • realizeReal r (laplacianField u) -
    realizeReal r (transportField u u) - realizeReal r (pressureGradient u f)

theorem rhsReal_eq_velocityPressureRhs (r ν : ℝ) (u f : SmoothField) :
    rhsReal r ν u f = velocityPressureRhs r ν u f := by
  simp only [rhsReal, velocityPressureRhs, realizeReal_pressureGradient, map_sub]
  abel

theorem hasDerivAt_velocity_pressure_iff (r ν : ℝ) (v : ℝ → SmoothField)
    (f : SmoothField) (t : ℝ) :
    HasDerivAt (fun q => realizeReal r (v q)) (rhsReal r ν (v t) f) t ↔
      HasDerivAt (fun q => realizeReal r (v q))
        (velocityPressureRhs r ν (v t) f) t := by
  rw [rhsReal_eq_velocityPressureRhs]

theorem Trajectory.velocity_pressure_equation {r ν T : ℝ}
    {E : Submodule ℝ SmoothField} {x y : Sobolev r}
    (w : RealOrderPhysicalTrajectories.Trajectory r ν E T x y)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (hs : t ∉ w.switches) :
    HasDerivAt (fun q => realizeReal r (w.state q))
      (velocityPressureRhs r ν (w.state t) (w.force t)) t := by
  rw [← rhsReal_eq_velocityPressureRhs]
  exact w.equation t ht hs

end FlowAnalysis.PhysicalPressureRecovery
