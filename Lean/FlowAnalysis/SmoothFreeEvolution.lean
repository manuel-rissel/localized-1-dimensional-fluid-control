module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSmoothSobolev
public import FlowAnalysis.PhysicalScaling

@[expose] public section

/-!
# Smooth free Navier--Stokes evolution

This interface contains only genuine physical free Navier--Stokes curves,
their initial condition, preservation of solenoidality, and their actual
Sobolev derivative equation. It assumes no pulse limit, availability,
replacement theorem, or controllability conclusion. For positive viscosity,
`ConstructedSmoothEvolution.freeData` constructs an inhabitant of this interface.

The equation is imposed only for nonnegative physical times. The curve has
an arbitrary spatially smooth solenoidal extension to negative times so that
the derivative at zero can be stated with `HasDerivAt`. No backward
Navier--Stokes evolution is required by this interface.
-/

noncomputable section

namespace FlowAnalysis.SmoothFreeEvolution

open Set RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalQuadratic ViscousProfiles PhysicalScaling

abbrev Plane := ℝ × ℝ

/-- The actual free right-hand side of the physical projected equation.
Its domain consists of smooth fields; it is not asserted bounded on Hm. -/
def rhs (m : ℕ) (ν : ℝ) (v : SmoothField) : Sobolev (m : ℝ) :=
  -ν • viscousSobolev m v (smooth v) (periodic v) -
    selfConvection m v (smooth v) (periodic v)

/-- The fields record the standard physical solution properties.
The same actual spatial curve is used at every Sobolev order. -/
structure Data (ν : ℝ) where
  curve : SmoothField → ℝ → SmoothField
  initial : ∀ v, curve v 0 = v
  divergence : ∀ v : SmoothField, (∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0) →
    ∀ t x, PhysicalStress.divergence (curve v t : Plane → Plane) x = 0
  hasDerivAt : ∀ v : SmoothField, (∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0) →
    ∀ m t, 0 ≤ t → HasDerivAt (fun s => realize m (curve v s))
      (rhs m ν (curve v t)) t

variable {ν : ℝ} (D : Data ν)

@[simp] theorem realize_initial (m : ℕ) (v : SmoothField) :
    realize m (D.curve v 0) = realize m v := by rw [D.initial]

theorem continuousAt_zero (m : ℕ) (v : SmoothField)
    (hv : ∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0) :
    ContinuousAt (fun t => realize m (D.curve v t)) 0 :=
  (D.hasDerivAt v hv m 0 le_rfl).continuousAt

theorem continuousOn_nonnegative (m : ℕ) (v : SmoothField)
    (hv : ∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0) :
    ContinuousOn (fun t => realize m (D.curve v t)) (Ici 0) :=
  fun t ht => (D.hasDerivAt v hv m t ht).continuousAt.continuousWithinAt

theorem continuousOn_interval (m : ℕ) (v : SmoothField)
    (hv : ∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0) (T : ℝ) :
    ContinuousOn (fun t => realize m (D.curve v t)) (Icc 0 T) :=
  (continuousOn_nonnegative D m v hv).mono (fun _ ht => ht.1)

/-- The actual equation in the residual convention of the existing pulse
estimates follows from the genuine derivative, without another PDE premise. -/
theorem residual_eq_zero (m : ℕ) (v : SmoothField)
    (hv : ∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    navierStokesResidual m (D.curve v t) (smooth _) (periodic _)
      (deriv (fun s => realize m (D.curve v s)) t) 0 ν = 0 := by
  rw [(D.hasDerivAt v hv m t ht).deriv]
  unfold navierStokesResidual rhs
  module

/-- An endpoint map agrees with the actual free physical curves on actual
smooth solenoidal initial fields. No limit or reachability is part of this
compatibility condition. Its behavior on other ambient vectors is separate. -/
def EndpointCompatible (m : ℕ)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ)) : Prop :=
  ∀ t, 0 ≤ t → ∀ v : SmoothField,
    (∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0) →
    Φ t (realize m v) = realize m (D.curve v t)

theorem endpoint_initial (m : ℕ)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : EndpointCompatible D m Φ) (v : SmoothField)
    (hv : ∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0) :
    Φ 0 (realize m v) = realize m v := by
  rw [hΦ 0 le_rfl v hv, D.initial]

end FlowAnalysis.SmoothFreeEvolution
