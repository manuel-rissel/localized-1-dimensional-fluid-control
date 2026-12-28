module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GreenLerayProjection
public import FlowAnalysis.SeparatedControlRegion
public import FlowAnalysis.LocalPointSpanningTorus
public import FlowAnalysis.PlanarDualSpanning
public import FlowAnalysis.GreenLerayKernel

@[expose] public section

/-!
# Finite global spanning by projections of actual localized zero-mean sources

The source class consists of actual compact smooth real planar fields,
with support in the lift of the prescribed quotient control region and
both actual planar component integrals zero.  This physical class is
independent of Sobolev order.  Its periodization is localized on the
quotient, and its constructed smooth projected representative agrees
with the actual full Leray projection in every natural Sobolev order.

Point values use the canonical smooth quotient representative.  Green
kernel detection supplies nonzero pairings at every observation, and
compactness selects finitely many of these genuine sources.  The result
is a finite pointwise-spanning family, with no asserted cardinality and
no control-reachability conclusion.
-/

noncomputable section

namespace FlowAnalysis.LocalizedProjectedSpanning

open Set MeasureTheory
open Periodization PeriodicVortices LocalTorusForcing LocalCoreTransport
open TorusFourier TorusSobolev TorusSmooth SobolevLens CoreTransportSobolev
open GreenLerayProjection LocalPointSpanningTorus ActuatorMean

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A physical source index.  In particular, neither its choice nor its
support, smoothness, or zero-mean requirements depend on Sobolev order. -/
structure Source (ω : Set Torus) where
  field : Plane → Plane
  smooth : ContDiff ℝ (⊤ : ℕ∞) field
  compact : HasCompactSupport field
  support : tsupport field ⊆ toTorus ⁻¹' ω
  mean_first : (∫ p, (field p).1) = 0
  mean_second : (∫ p, (field p).2) = 0

variable {ω : Set Torus}

def input (s : Source ω) : Plane → Plane := periodizeVector 1 s.field

theorem input_contDiff (s : Source ω) : ContDiff ℝ (⊤ : ℕ∞) (input s) :=
  periodizeVector_contDiff_of_compact zero_lt_one s.compact s.smooth

theorem input_periodic (s : Source ω) (p : Plane) (n : Lattice) :
    input s (p + shift 1 n) = input s p :=
  periodizeVector_shift 1 s.field p n

def inputSmooth (s : Source ω) : SmoothVector :=
  ofPeriodicPlanar (input s) (input_contDiff s) (input_periodic s)

def inputSobolev (m : ℕ) (s : Source ω) : Sobolev (m : ℝ) :=
  planarSobolev m (input s) (input_contDiff s) (input_periodic s)

def velocity (s : Source ω) : Plane → Plane := projectedField s.field

theorem velocity_contDiff (s : Source ω) : ContDiff ℝ (⊤ : ℕ∞) (velocity s) :=
  projectedField_contDiff s.field s.smooth s.compact

theorem velocity_periodic (s : Source ω) (p : Plane) (n : Lattice) :
    velocity s (p + shift 1 n) = velocity s p :=
  projectedField_periodic s.field p n

theorem velocity_divergence (s : Source ω) (p : Plane) :
    PhysicalStress.divergence (velocity s) p = 0 :=
  projectedField_divergence s.field s.smooth s.compact p

def velocitySmooth (s : Source ω) : SmoothVector :=
  ofPeriodicPlanar (velocity s) (velocity_contDiff s) (velocity_periodic s)

def velocitySobolev (m : ℕ) (s : Source ω) : Sobolev (m : ℝ) :=
  planarSobolev m (velocity s) (velocity_contDiff s) (velocity_periodic s)

/-- This is the pointwise value of the genuine smooth projected field,
rather than evaluation of an arbitrary L2 representative. -/
def value (s : Source ω) : Torus → Plane :=
  quotientValue (velocity s) (velocity_contDiff s) (velocity_periodic s)

theorem value_toTorus (s : Source ω) (x : Plane) :
    value s (toTorus x) = velocity s x := rfl

theorem value_continuous (s : Source ω) : Continuous (value s) :=
  quotientValue_continuous (velocity s) (velocity_contDiff s) (velocity_periodic s)

/-- The actual continuous quotient input, including its topological
support boundary, is supported inside the prescribed control region. -/
theorem input_tsupport_subset (s : Source ω) :
    tsupport (vectorContinuous (inputSmooth s)) ⊆ ω := by
  apply (periodizeVector_quotient_tsupport_subset s.field s.compact
    (input_contDiff s)).trans
  rintro q ⟨p, hp, rfl⟩
  exact s.support hp

theorem input_mean_zero (m : ℕ) (s : Source ω) :
    mean (inputSobolev m s).1 = 0 :=
  planarSobolev_mean_zero_of_periodize m (input s) s.field
    (input_contDiff s) (input_periodic s) s.smooth s.compact rfl
    s.mean_first s.mean_second

/-- The physical projected representative agrees with the full Fourier
Leray map simultaneously in every natural Sobolev order. -/
theorem projection_input (m : ℕ) (s : Source ω) :
    projection (m : ℝ) (inputSobolev m s) = velocitySobolev m s :=
  projection_planarSobolev m s.field s.smooth s.compact

theorem velocity_mean_zero (m : ℕ) (s : Source ω) :
    mean (velocitySobolev m s).1 = 0 :=
  projectedField_mean_zero_of_integrals_zero m s.field s.smooth s.compact
    s.mean_first s.mean_second

/-- The actual Green representation converts the constructed localized
Hessian test into a nonzero pairing with a genuine projected point value.
The test is constructed anew for the observation and direction, while
its source index remains an element of the fixed physical source class. -/
theorem directional_detection (hω : IsOpen ω) (hne : ω.Nonempty)
    (q : Torus) (e : Plane) (he : e ≠ 0) :
    ∃ s : Source ω, GreenLogarithm.dot e (value s q) ≠ 0 := by
  obtain ⟨x, rfl⟩ := toTorus_surjective q
  obtain ⟨h, hh, hc, hs, hsep, _, hz₁, hz₂, _, hn⟩ :=
    SeparatedControlRegion.exists_localized_zero_mean_hessian_test x hω hne he
  let s : Source ω := ⟨h, hh, hc, hs, hz₁, hz₂⟩
  refine ⟨s, ?_⟩
  rw [value_toTorus]
  change GreenLogarithm.dot e (projectedField h x) ≠ 0
  rw [GreenLerayKernel.projectedField_eq_kernel_integral h hh hc x hsep]
  have hsmul (a : ℝ) (v : Plane) :
      GreenLogarithm.dot e (a • v) = a * GreenLogarithm.dot e v := by
    simp only [GreenLogarithm.dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hsmul]
  exact mul_ne_zero (neg_ne_zero.mpr
    (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))) hn

/-- All quotient observations, including points outside the control
region, are spanned by actual projected localized zero-mean sources. -/
theorem span_values_eq_top (hω : IsOpen ω) (hne : ω.Nonempty) (q : Torus) :
    Submodule.span ℝ (Set.range (fun s : Source ω => value s q)) = ⊤ :=
  PlanarDualSpanning.span_eq_top_of_directional_detection
    (fun s : Source ω => value s q) (directional_detection hω hne q)

/-- Compactness selects a finite subfamily of the same physical source
class, with no dependence on a Sobolev order. -/
theorem exists_finite_spanning_family (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ indices : Finset (Source ω), ∀ q : Torus,
      Submodule.span ℝ ((fun s => value s q) '' (indices : Set (Source ω))) = ⊤ :=
  FiniteSpanning.exists_finite_spanning_family (fun s : Source ω => value s)
    value_continuous (span_values_eq_top hω hne)

/-- The finite family retains literal source localization and genuine
zero Haar means, and the same fields satisfy the actual Leray identity
simultaneously in every natural Sobolev order. -/
theorem exists_finite_localized_projected_spanning_family
    (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ indices : Finset (Source ω),
      (∀ q : Torus,
        Submodule.span ℝ ((fun s => value s q) '' (indices : Set (Source ω))) = ⊤) ∧
      ∀ s ∈ indices,
        tsupport (vectorContinuous (inputSmooth s)) ⊆ ω ∧
        (∀ p, PhysicalStress.divergence (velocity s) p = 0) ∧
        ∀ m : ℕ, mean (inputSobolev m s).1 = 0 ∧
          mean (velocitySobolev m s).1 = 0 ∧
          projection (m : ℝ) (inputSobolev m s) = velocitySobolev m s := by
  obtain ⟨indices, hspan⟩ := exists_finite_spanning_family hω hne
  exact ⟨indices, hspan, fun s _ =>
    ⟨input_tsupport_subset s, velocity_divergence s,
      fun m => ⟨input_mean_zero m s, velocity_mean_zero m s, projection_input m s⟩⟩⟩

/-- A finite determinant certificate has a strictly positive lower bound
over the entire actual compact quotient torus.  Its indices still name
the original localized, zero-mean physical sources. -/
theorem exists_uniform_det_cover (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ pairs : Finset (Source ω × Source ω), ∃ c : ℝ, 0 < c ∧
      (∀ q : Torus, ∃ p ∈ pairs,
        FlowAccessibility.planeDet (value p.1 q) (value p.2 q) ≠ 0) ∧
      ∀ q : Torus, c ≤ FiniteSpanning.determinantWeight
        (fun s : Source ω => value s) pairs q :=
  FiniteSpanning.exists_uniform_det_cover (fun s : Source ω => value s)
    value_continuous (span_values_eq_top hω hne)

end FlowAnalysis.LocalizedProjectedSpanning
