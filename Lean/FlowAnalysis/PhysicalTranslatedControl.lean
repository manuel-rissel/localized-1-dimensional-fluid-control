module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalTranslation
public import FlowAnalysis.PhysicalControlReachability
public import FlowAnalysis.ActuatorLocalization

@[expose] public section

/-!
# Spatial translation of actual physical controlled Navier--Stokes arcs

The genuine spatial derivatives, negative Laplacian and self transport
commute with translation of actual smooth periodic fields. The actual
Sobolev translation operator commutes with the full Leray projection, so
the complete physical Navier--Stokes right-hand side is covariant.

An actual solution arc, with its literal physical force, is translated
without any new existence or stability assumption. Finite concatenations
therefore transport to the translated physical actuator span with exactly
the same duration. Localization is transported before projection.
-/

noncomputable section

namespace FlowAnalysis.PhysicalTranslatedControl

open Set RealSmoothSobolev TorusSobolev PhysicalStress PhysicalQuadratic ViscousProfiles
open PhysicalTranslation PhysicalControlReachability LocalTorusForcing TorusFourier
open CoreTransportSobolev

abbrev Plane := ℝ × ℝ

private theorem directionalWord_translate (f : Plane → ℝ) (z : Plane) (vs : List Plane) :
    Concentration.directionalWord vs (fun p => f (p - z)) =
      fun p => Concentration.directionalWord vs f (p - z) := by
  induction vs generalizing f with
  | nil => rfl
  | cons d vs ih =>
    simp only [Concentration.directionalWord]
    have he : (fun p => fderiv ℝ (fun q => f (q - z)) p d) =
        fun p => fderiv ℝ f (p - z) d := by
      funext p
      rw [fderiv_comp_sub]
    rw [he]
    exact ih (fun p => fderiv ℝ f p d)

private theorem scalarNegativeLaplacian_translate (f : Plane → ℝ) (z p : Plane) :
    scalarNegativeLaplacian (fun q => f (q - z)) p = scalarNegativeLaplacian f (p - z) := by
  unfold scalarNegativeLaplacian
  rw [directionalWord_translate f z [(1, 0), (1, 0)],
    directionalWord_translate f z [(0, 1), (0, 1)]]

/-- Covariance of the actual componentwise negative Laplacian. -/
theorem negativeLaplacian_translate (z : Plane) (u : SmoothField) (p : Plane) :
    negativeLaplacian (PhysicalTranslation.translate z u) p = negativeLaplacian u (p - z) :=
  Prod.ext (scalarNegativeLaplacian_translate (fun q => ((u : Plane → Plane) q).1) z p)
    (scalarNegativeLaplacian_translate (fun q => ((u : Plane → Plane) q).2) z p)

/-- Covariance of the actual nonlinear spatial derivative, before projection. -/
theorem transport_translate (z : Plane) (u v : SmoothField) (p : Plane) :
    transport (PhysicalTranslation.translate z u) (PhysicalTranslation.translate z v) p = transport u v (p - z) := by
  change fderiv ℝ (fun q => (v : Plane → Plane) (q - z)) p
    ((u : Plane → Plane) (p - z)) = _
  rw [fderiv_comp_sub]
  rfl

def laplacianField (u : SmoothField) : SmoothField :=
  ⟨negativeLaplacian u, negativeLaplacian_contDiff (smooth u),
    negativeLaplacian_periodic (periodic u)⟩

def transportField (u v : SmoothField) : SmoothField :=
  ⟨transport u v, transport_contDiff (smooth u) (smooth v),
    transport_periodic (periodic u) (periodic v)⟩

theorem laplacianField_translate (z : Plane) (u : SmoothField) :
    laplacianField (PhysicalTranslation.translate z u) = PhysicalTranslation.translate z (laplacianField u) :=
  Subtype.ext (funext (negativeLaplacian_translate z u))

theorem transportField_translate (z : Plane) (u v : SmoothField) :
    transportField (PhysicalTranslation.translate z u) (PhysicalTranslation.translate z v) = PhysicalTranslation.translate z (transportField u v) :=
  Subtype.ext (funext (transport_translate z u v))

theorem operator_viscousSobolev (m : ℕ) (z : Plane) (u : SmoothField) :
    operator m z (viscousSobolev m u (smooth u) (periodic u)) =
      viscousSobolev m (PhysicalTranslation.translate z u) (smooth _) (periodic _) := by
  change operator m z (realize m (laplacianField u)) =
    realize m (laplacianField (PhysicalTranslation.translate z u))
  rw [operator_realize, laplacianField_translate]

theorem operator_selfConvection (m : ℕ) (z : Plane) (u : SmoothField) :
    operator m z (selfConvection m u (smooth u) (periodic u)) =
      selfConvection m (PhysicalTranslation.translate z u) (smooth _) (periodic _) := by
  change operator m z (projection (m : ℝ) (realize m (transportField u u))) =
    projection (m : ℝ) (realize m (transportField (PhysicalTranslation.translate z u) (PhysicalTranslation.translate z u)))
  rw [operator_projection, operator_realize, transportField_translate]

/-- The actual physical forced Navier--Stokes right-hand side is covariant,
including viscosity, nonlinear transport and the full Leray projection. -/
theorem rhs_translate (m : ℕ) (ν : ℝ) (z : Plane) (u f : SmoothField) :
    rhs m ν (PhysicalTranslation.translate z u) (PhysicalTranslation.translate z f) = operator m z (rhs m ν u f) := by
  change rhs m ν (PhysicalTranslation.translate z u) (PhysicalTranslation.translate z f) =
    ((operator m z).restrictScalars ℝ) (rhs m ν u f)
  simp only [rhs, map_sub, map_smul]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [operator_projection, operator_realize, operator_viscousSobolev, operator_selfConvection]

/-- Translation of the physical force space, before taking its realization. -/
def space (z : Plane) (E : Submodule ℝ SmoothField) : Submodule ℝ SmoothField :=
  E.map (PhysicalTranslation.translate z)

theorem space_span {ι : Type*} (z : Plane) (f : ι → SmoothField) :
    space z (Submodule.span ℝ (Set.range f)) =
      Submodule.span ℝ (Set.range (fun i => PhysicalTranslation.translate z (f i))) := by
  rw [space, Submodule.map_span, ← Set.range_comp]
  rfl

/-- An actual translated physical solution arc has exactly the original
duration. Its state and its applied force are literal spatial translates. -/
def arcTranslate {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (z : Plane) (a : Arc m ν E T x y) :
    Arc m ν (space z E) T (operator m z x) (operator m z y) where
  duration_nonneg := a.duration_nonneg
  state := fun t => PhysicalTranslation.translate z (a.state t)
  force := fun t => PhysicalTranslation.translate z (a.force t)
  state_continuous := by
    simpa only [Function.comp_def, operator_realize] using
      (operator m z).continuous.comp_continuousOn a.state_continuous
  force_continuous := by
    simpa only [Function.comp_def, operator_realize] using
      (operator m z).continuous.comp_continuousOn a.force_continuous
  state_divergence := by
    intro t ht p
    rw [translate_divergence]
    exact a.state_divergence t ht (p - z)
  force_mem := fun t ht => Submodule.mem_map.mpr ⟨a.force t, a.force_mem t ht, rfl⟩
  equation := by
    intro t ht
    rw [rhs_translate]
    simpa only [operator_realize] using
      operator_hasDerivAt m z (a.equation t ht)
  initial := by rw [← operator_realize, a.initial]
  terminal := by rw [← operator_realize, a.terminal]

@[simp] theorem arcTranslate_state {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (z : Plane) (a : Arc m ν E T x y) (t : ℝ) :
    (arcTranslate z a).state t = PhysicalTranslation.translate z (a.state t) := rfl

@[simp] theorem arcTranslate_force {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (z : Plane) (a : Arc m ν E T x y) (t : ℝ) :
    (arcTranslate z a).force t = PhysicalTranslation.translate z (a.force t) := rfl

/-- Covariance of actual finite physical solution words. No compatibility
of abstract reachable sets or translated solution data is assumed. -/
theorem reaches_translate {m : ℕ} {ν T : ℝ} {E : Submodule ℝ SmoothField}
    {x y : Sobolev (m : ℝ)} (z : Plane) (h : Reaches m ν E T x y) :
    Reaches m ν (space z E) T (operator m z x) (operator m z y) := by
  induction h with
  | refl => exact Reaches.refl _
  | appendArc _ ha ih => exact Reaches.appendArc ih ⟨arcTranslate z ha.some⟩

/-- Localization of every member of the translated physical space. The
spatial condition is evaluated at p-z, exactly as in the actual force. -/
theorem space_vanishes_outside (z : Plane) (E : Submodule ℝ SmoothField) (K : Set Torus)
    (hE : ∀ f ∈ E, ∀ p, toTorus p ∉ K → (f : Plane → Plane) p = 0)
    (f : SmoothField) (hf : f ∈ space z E) (p : Plane) (hp : toTorus (p - z) ∉ K) :
    (f : Plane → Plane) p = 0 := by
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
  exact hE g hg (p - z) hp

/-- Zero actual physical mean is preserved for the entire translated
physical actuator span, before any projection. -/
theorem space_mean_zero (z : Plane) (E : Submodule ℝ SmoothField)
    (hE : ∀ f ∈ E, PhysicalMean.physicalMean (f : Plane → Plane) = 0)
    (f : SmoothField) (hf : f ∈ space z E) :
    PhysicalMean.physicalMean (f : Plane → Plane) = 0 := by
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
  rw [translate_mean]
  exact hE g hg

end FlowAnalysis.PhysicalTranslatedControl
