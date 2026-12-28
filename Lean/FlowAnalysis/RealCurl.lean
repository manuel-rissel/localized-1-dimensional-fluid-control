module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealBiotSavart
public import FlowAnalysis.PhysicalMean

@[expose] public section

/-!
# Actual real curl, its bounded extension, and physical inverse-curl identities

Curl is differentiated on the plane before its Sobolev realization is taken.
Its one-order loss is explicit. The resulting completed operator agrees with
the constructed Fourier curl, and actual Biot--Savart velocity has
zero divergence and mean and the prescribed mean-zero scalar curl.
-/

noncomputable section

namespace FlowAnalysis.RealCurl

open Set MeasureTheory TorusFourier TorusSmooth TorusSobolev TorusSolenoidal SmoothSobolev
open TorusLaplacian PeriodicInverseLaplacian SmoothVorticity SobolevLens
open CoreTransportSobolev FourierLeray LocalTorusForcing RealVorticity RealSmoothSobolev
open PhysicalStress GlobalVectorCalculus PhysicalMean

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

theorem ofPeriodicPlanar_curl (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (p : Plane) :
    pullback (curlScalar (ofPeriodicPlanar u hu hp)).val p = (planarCurl u p : ℂ) := by
  change fderiv ℝ (fun q => ((u q).2 : ℂ)) p (1, 0) -
    fderiv ℝ (fun q => ((u q).1 : ℂ)) p (0, 1) = _
  rw [fderiv_complexify (hu.snd.differentiable (by simp) p),
    fderiv_complexify (hu.fst.differentiable (by simp) p)]
  simp only [planarCurl, directional, Complex.ofReal_sub]

/-- The physical curl is explicitly encoded as its first real component. -/
def physicalCurl (u : Plane → Plane) : Plane → Plane := fun p => (planarCurl u p, 0)

theorem physicalCurl_contDiff (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalCurl u) := (planarCurl_contDiff hu).prodMk contDiff_const

theorem physicalCurl_periodic (u : Plane → Plane)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (p : Plane)
    (n : Periodization.Lattice) :
    physicalCurl u (p + Periodization.shift 1 n) = physicalCurl u p := by
  rw [physicalCurl, physicalCurl, planarCurl_periodic hp]

theorem physicalCurl_quotient (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    ofPeriodicPlanar (physicalCurl u) (physicalCurl_contDiff u hu)
      (physicalCurl_periodic u hp) = curlSmooth (ofPeriodicPlanar u hu hp) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  fin_cases i
  · exact (ofPeriodicPlanar_curl u hu hp p).symm
  · rfl

theorem physicalCurl_planarSobolev (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    curlNat m (planarSobolev (m + 1) u hu hp) =
      planarSobolev m (physicalCurl u) (physicalCurl_contDiff u hu)
        (physicalCurl_periodic u hp) := by
  change curlNat m (ofSmoothVector (m + 1) (ofPeriodicPlanar u hu hp)) =
    ofSmoothVector m _
  rw [curl_ofSmoothVector, physicalCurl_quotient]

/-- The actual smooth real curl field. -/
def field (v : SmoothField) : SmoothField :=
  ⟨physicalCurl v, physicalCurl_contDiff v (smooth v), physicalCurl_periodic v (periodic v)⟩

theorem realize_field (m : ℕ) (v : SmoothField) :
    realize m (field v) = (curlNat m).restrictScalars ℝ (realize (m + 1) v) :=
  (physicalCurl_planarSobolev m v (smooth v) (periodic v)).symm

def smoothOperator : SmoothField →ₗ[ℝ] SmoothField where
  toFun := field
  map_add' u v := by
    apply realize_injective 0
    change realize 0 (field (u + v)) = realize 0 (field u + field v)
    rw [map_add, realize_field, realize_field, realize_field, map_add, map_add]
  map_smul' c v := by
    apply realize_injective 0
    change realize 0 (field (c • v)) = realize 0 (c • field v)
    rw [map_smul, realize_field, realize_field, map_smul, map_smul]

theorem smoothOperator_norm_le (m : ℕ) (v : SmoothField) :
    ‖realize m (smoothOperator v)‖ ≤ (4 * Real.pi) * ‖realize (m + 1) v‖ := by
  change ‖realize m (field v)‖ ≤ _
  rw [realize_field]
  exact curlNat_norm_le m _

theorem smoothOperator_bounded (m : ℕ) : boundedOnSmooth (m + 1) m smoothOperator :=
  ⟨4 * Real.pi, by positivity, smoothOperator_norm_le m⟩

def curl (m : ℕ) : Space (m + 1) →L[ℝ] Space m :=
  extendOperator (m + 1) m smoothOperator (smoothOperator_bounded m)

@[simp] theorem curl_ofSmooth (m : ℕ) (v : SmoothField) :
    curl m (ofSmooth (m + 1) v) = ofSmooth m (smoothOperator v) :=
  extendOperator_ofSmooth (m + 1) m smoothOperator (smoothOperator_bounded m) v

theorem curl_norm_le (m : ℕ) (v : Space (m + 1)) :
    ‖curl m v‖ ≤ (4 * Real.pi) * ‖v‖ :=
  extendOperator_norm_le (m + 1) m smoothOperator (smoothOperator_bounded m)
    (4 * Real.pi) (smoothOperator_norm_le m) v

theorem ambient_curl (m : ℕ) :
    (ambient m).comp (curl m) = ((curlNat m).restrictScalars ℝ).comp (ambient (m + 1)) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense (m + 1)).equalizer
    ((ambient m).continuous.comp (curl m).continuous)
    (((curlNat m).restrictScalars ℝ).continuous.comp (ambient (m + 1)).continuous)
  funext v
  simp only [Function.comp_apply, curl_ofSmooth, ambient_ofSmooth]
  exact realize_field m v

/-- The constructed real inverse-curl velocity is physically divergence free. -/
theorem physicalBiot_divergence (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (p : Plane) :
    divergence (physicalBiot u hu hp) p = 0 := by
  have h := biotSmooth_hasZeroDivergence (ofPeriodicPlanar u hu hp) p
  rw [← physicalBiot_quotient] at h
  change pullback (divergenceScalar (ofPeriodicPlanar (physicalBiot u hu hp)
    (physicalBiot_contDiff u hu hp) (physicalBiot_periodic u hu hp))).val p = 0 at h
  rw [ofPeriodicPlanar_divergence] at h
  exact_mod_cast h

/-- Its actual physical mean is zero. -/
theorem physicalBiot_mean_zero (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    physicalMean (physicalBiot u hu hp) = 0 := by
  apply (physicalMean_zero_iff 1 _ (physicalBiot_contDiff u hu hp)
    (physicalBiot_periodic u hu hp)).mpr
  change mean (vectorL2 (ofPeriodicPlanar _ _ _)) = 0
  rw [physicalBiot_quotient]
  exact biotSmooth_mean_zero _

theorem scalarMean_first (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    scalarMean (ofPeriodicPlanar u hu hp 0) = ((physicalMean u).1 : ℂ) := by
  rw [scalarMean_eq_fourier_zero, ← vectorL2_fourier_component, fourier_zero_eq_mean]
  exact fourierMean_first 0 u hu hp

/-- Exact physical curl recovery, with its necessary mean subtraction. -/
theorem physicalBiot_curl (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (p : Plane) :
    planarCurl (physicalBiot u hu hp) p = (u p).1 - (physicalMean u).1 := by
  have h := congrArg (fun f : SmoothScalar => pullback f.val p)
    (curlScalar_biotSmooth (ofPeriodicPlanar u hu hp))
  rw [← physicalBiot_quotient] at h
  rw [ofPeriodicPlanar_curl] at h
  change (planarCurl (physicalBiot u hu hp) p : ℂ) =
    ((u p).1 : ℂ) - scalarMean (ofPeriodicPlanar u hu hp 0) at h
  rw [scalarMean_first] at h
  exact_mod_cast h

end FlowAnalysis.RealCurl
