module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothVorticity
public import FlowAnalysis.RealSmoothSobolev

@[expose] public section

/-!
# Real physical Biot--Savart and its Sobolev gain

The inverse negative Laplacian commutes with every continuous real-linear
map on complex scalars, proved by actual differentiation, integration and
mean-zero Poisson uniqueness. In particular real data give a real solution.
This identifies the bounded Fourier operators with actual smooth real
periodic fields, which is needed for extension to the real Sobolev closures.
-/

noncomputable section

namespace FlowAnalysis.RealVorticity

open Set MeasureTheory TorusFourier TorusSmooth TorusSolenoidal SmoothSobolev
open TorusLaplacian PeriodicInverseLaplacian SmoothVorticity SobolevLens
open CoreTransportSobolev FourierLeray LocalTorusForcing

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

/-- Apply a real-linear map to the actual complex-valued smooth scalar. -/
def mapScalar (L : ℂ →L[ℝ] ℂ) (f : SmoothScalar) : SmoothScalar :=
  ⟨⟨fun q => L (f.val q), L.continuous.comp f.val.continuous⟩,
    L.contDiff.comp f.property⟩

@[simp] theorem mapScalar_apply (L : ℂ →L[ℝ] ℂ) (f : SmoothScalar) (q : Torus) :
    (mapScalar L f).val q = L (f.val q) := rfl

theorem mapScalar_derivative (L : ℂ →L[ℝ] ℂ) (f : SmoothScalar) (j : Fin 2) :
    mapScalar L (derivative f j) = derivative (mapScalar L f) j := by
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  change L (fderiv ℝ (pullback f.val) p (DistributionAffine2D.coordinateDirection j)) =
    fderiv ℝ (fun y => L (pullback f.val y)) p (DistributionAffine2D.coordinateDirection j)
  have h := (L.hasFDerivAt.comp p
    ((f.property.differentiable (by simp) p).hasFDerivAt)).fderiv
  exact (congrArg (fun A : Plane →L[ℝ] ℂ => A (DistributionAffine2D.coordinateDirection j)) h).symm

theorem mapScalar_sub (L : ℂ →L[ℝ] ℂ) (f g : SmoothScalar) :
    mapScalar L (TorusSmooth.sub f g) = TorusSmooth.sub (mapScalar L f) (mapScalar L g) := by
  apply Subtype.ext
  ext q
  exact L.map_sub _ _

theorem mapScalar_constant (L : ℂ →L[ℝ] ℂ) (c : ℂ) :
    mapScalar L (constantScalar c) = constantScalar (L c) := by
  apply Subtype.ext
  ext q
  rfl

theorem mapScalar_mean (L : ℂ →L[ℝ] ℂ) (f : SmoothScalar) :
    scalarMean (mapScalar L f) = L (scalarMean f) :=
  L.integral_comp_comm (f.val.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem mapScalar_negativeLaplacian (L : ℂ →L[ℝ] ℂ) (f : SmoothScalar) :
    mapScalar L (negativeLaplacianScalar f) = negativeLaplacianScalar (mapScalar L f) := by
  have h00 := mapScalar_derivative L (derivative f 0) 0
  have h11 := mapScalar_derivative L (derivative f 1) 1
  rw [mapScalar_derivative L f 0] at h00
  rw [mapScalar_derivative L f 1] at h11
  apply Subtype.ext
  ext q
  have h0 := congrArg (fun g : SmoothScalar => g.val q) h00
  have h1 := congrArg (fun g : SmoothScalar => g.val q) h11
  change L (-((derivative (derivative f 0) 0).val q +
      (derivative (derivative f 1) 1).val q)) =
    -((derivative (derivative (mapScalar L f) 0) 0).val q +
      (derivative (derivative (mapScalar L f) 1) 1).val q)
  rw [map_neg, map_add]
  exact congrArg Neg.neg (congrArg₂ (· + ·) h0 h1)

/-- Real-linearity of the actual inverse is derived from Poisson uniqueness. -/
theorem inverseLaplacian_mapScalar (L : ℂ →L[ℝ] ℂ) (f : SmoothScalar) :
    inverseLaplacian (mapScalar L f) = mapScalar L (inverseLaplacian f) := by
  apply negativeLaplacian_injective_on_mean_zero
  · exact inverseLaplacian_mean_zero _
  · rw [mapScalar_mean, inverseLaplacian_mean_zero, map_zero]
  · rw [negativeLaplacian_inverse, ← mapScalar_negativeLaplacian,
      negativeLaplacian_inverse, mapScalar_sub, mapScalar_constant, mapScalar_mean]

/-- Projection onto the real axis, as an actual real-linear map. -/
def realProjection : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

theorem realProjection_ofReal (x : ℝ) : realProjection (x : ℂ) = (x : ℂ) := by
  simp [realProjection]

theorem mapScalar_real_ofPeriodic (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (i : Fin 2) :
    mapScalar realProjection (ofPeriodicPlanar u hu hp i) = ofPeriodicPlanar u hu hp i := by
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  fin_cases i
  · exact realProjection_ofReal (u p).1
  · exact realProjection_ofReal (u p).2

theorem biotSmooth_real (u : SmoothVector)
    (hu : ∀ i, mapScalar realProjection (u i) = u i) (i : Fin 2) :
    mapScalar realProjection (biotSmooth u i) = biotSmooth u i := by
  have hi : mapScalar realProjection (inverseLaplacian (u 0)) = inverseLaplacian (u 0) := by
    rw [← inverseLaplacian_mapScalar, hu 0]
  have hd (j : Fin 2) :
      mapScalar realProjection (derivative (inverseLaplacian (u 0)) j) =
        derivative (inverseLaplacian (u 0)) j := by rw [mapScalar_derivative, hi]
  fin_cases i
  · exact hd 1
  · apply Subtype.ext
    ext q
    have h := congrArg (fun g : SmoothScalar => g.val q) (hd 0)
    change realProjection (-((derivative (inverseLaplacian (u 0)) 0).val q)) =
      -((derivative (inverseLaplacian (u 0)) 0).val q)
    rw [map_neg]
    exact congrArg Neg.neg h

/-- The actual smooth real velocity obtained from the first component of a
physical smooth field. Its second input component is intentionally ignored. -/
def physicalBiot (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) : Plane → Plane := fun p =>
  ((pullback (biotSmooth (ofPeriodicPlanar u hu hp) 0).val p).re,
    (pullback (biotSmooth (ofPeriodicPlanar u hu hp) 1).val p).re)

theorem physicalBiot_contDiff (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalBiot u hu hp) :=
  (Complex.reCLM.contDiff.comp (biotSmooth (ofPeriodicPlanar u hu hp) 0).property).prodMk
    (Complex.reCLM.contDiff.comp (biotSmooth (ofPeriodicPlanar u hu hp) 1).property)

theorem physicalBiot_periodic (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (p : Plane)
    (n : Periodization.Lattice) :
    physicalBiot u hu hp (p + Periodization.shift 1 n) = physicalBiot u hu hp p := by
  unfold physicalBiot
  rw [pullback_shift, pullback_shift]

theorem physicalBiot_quotient (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    ofPeriodicPlanar (physicalBiot u hu hp) (physicalBiot_contDiff u hu hp)
      (physicalBiot_periodic u hu hp) = biotSmooth (ofPeriodicPlanar u hu hp) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  have h := congrArg (fun f : SmoothScalar => f.val (toTorus p))
    (biotSmooth_real (ofPeriodicPlanar u hu hp) (mapScalar_real_ofPeriodic u hu hp) i)
  fin_cases i
  · exact h
  · exact h

/-- Exact equality between the actual physical representative and the
bounded one-order smoothing operator. -/
theorem physicalBiot_planarSobolev (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    biotNat m (planarSobolev m u hu hp) =
      planarSobolev (m + 1) (physicalBiot u hu hp) (physicalBiot_contDiff u hu hp)
        (physicalBiot_periodic u hu hp) := by
  change biotNat m (ofSmoothVector m (ofPeriodicPlanar u hu hp)) =
    ofSmoothVector (m + 1) _
  rw [biot_ofSmoothVector, physicalBiot_quotient]

theorem physicalBiot_norm_le (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    ‖planarSobolev (m + 1) (physicalBiot u hu hp) (physicalBiot_contDiff u hu hp)
      (physicalBiot_periodic u hu hp)‖ ≤ 2 * ‖planarSobolev m u hu hp‖ := by
  rw [← physicalBiot_planarSobolev]
  exact biotNat_norm_le m _

end FlowAnalysis.RealVorticity
