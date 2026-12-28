module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Viscosity
public import ScalarForcing.CoastCauchy
public import ScalarForcing.CoastLimit

/-!
# Existence for the affine equation on a moving Euler background

The input consists of the actual smooth free Navier–Stokes evolution,
an Euler trajectory and one smooth solenoidal initial velocity. The proof
uses the vanishing-viscosity approximation with parameter 1/(k+1).
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Coast

open FlowAnalysis RealSmoothSobolev PhysicalPhaseSpace

attribute [local irreducible] TorusSobolev.HasOrder

/-- Nonautonomous affine existence on an arbitrary positive finite interval. -/
theorem exists_affine {ν h : ℝ} {Y : ℝ → SmoothField}
    (D : SmoothFreeEvolution.Data ν) (hν : 0 ≤ ν) (hh : 0 < h) (hY : Euler h Y)
    (u : SmoothField) (hu : u ∈ solenoidalFields) :
    ∃ W : ℝ → SmoothField, Affine ν h Y W ∧ W 0 = u := by
  let V (k : ℕ) := approximation D Y u ((k:ℝ)+1)⁻¹
  have hi : ∀ k, V k 0 = u := fun k => approximation_initial D Y u _
  have hv : ∀ k : ℕ, Viscous ν h ((k:ℝ)+1)⁻¹ Y (V k) :=
    fun k => approximation_viscous D hY hh hu (by positivity)
  have hb := all_bounds hν hh hY.background u V hi hv
  have hc := viscous_cauchy hν hh hY.background u V hi hb hv
  exact of_limit hν hh hY.background u V hi (fun k => (hv k).sol) hc hb
    (fun k n t ht => ((hv k).deriv n t ht).hasDerivWithinAt)

end ControlFoundations.ScalarForcing.Coast
