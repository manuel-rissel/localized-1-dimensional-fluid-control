module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealCurl
public import FlowAnalysis.PhysicalVorticityUniqueness

@[expose] public section

/-!
# Actual smooth real Hodge reconstruction

Biot--Savart composed with the genuine physical curl is the identity on
smooth periodic divergence-free fields of zero actual mean. The proof
retains the mean condition explicitly and uses actual Hodge uniqueness.
-/

noncomputable section

namespace FlowAnalysis.SmoothVelocityHodge

open Set RealSmoothSobolev PhysicalMean PhysicalStress GlobalVectorCalculus

abbrev Plane := ℝ × ℝ

/-- The actual curl of a smooth velocity is mean zero. -/
theorem curlField_mean_zero (v : SmoothField) :
    physicalMean (RealCurl.smoothOperator v : Plane → Plane) = 0 := by
  apply (physicalMean_zero_iff 0 _ (smooth _) (periodic _)).mpr
  change TorusFourier.mean (TorusSmooth.vectorL2 (SobolevLens.ofPeriodicPlanar
    (RealCurl.physicalCurl v) (RealCurl.physicalCurl_contDiff v (smooth v))
      (RealCurl.physicalCurl_periodic v (periodic v)))) = 0
  rw [RealCurl.physicalCurl_quotient v (smooth v) (periodic v)]
  exact SmoothVorticity.curlSmooth_mean_zero _

/-- Two actual smooth periodic velocities with the same divergence, curl
and mean agree pointwise. The mean hypothesis cannot be omitted. -/
theorem eq_of_divergence_curl_mean (u v : SmoothField)
    (hu : ∀ x, divergence (u : Plane → Plane) x = 0)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0)
    (hc : ∀ x, planarCurl (u : Plane → Plane) x = planarCurl (v : Plane → Plane) x)
    (hm : physicalMean (u : Plane → Plane) = physicalMean (v : Plane → Plane)) : u = v := by
  have hd (x : Plane) : divergence (u - v : SmoothField) x = 0 := by
    change divergence (fun y => (u : Plane → Plane) y - (v : Plane → Plane) y) x = 0
    simp only [divergence, Prod.fst_sub, Prod.snd_sub,
      GlobalVectorCalculus.directional_sub ((smooth u).differentiable (by simp) x).fst
        ((smooth v).differentiable (by simp) x).fst,
      GlobalVectorCalculus.directional_sub ((smooth u).differentiable (by simp) x).snd
        ((smooth v).differentiable (by simp) x).snd]
    have h1 := hu x
    have h2 := hv x
    unfold divergence at h1 h2
    linarith
  have hcurl (x : Plane) : planarCurl (u - v : SmoothField) x = 0 := by
    change planarCurl (fun y => (u : Plane → Plane) y - (v : Plane → Plane) y) x = 0
    simp only [planarCurl, Prod.fst_sub, Prod.snd_sub,
      GlobalVectorCalculus.directional_sub ((smooth u).differentiable (by simp) x).fst
        ((smooth v).differentiable (by simp) x).fst,
      GlobalVectorCalculus.directional_sub ((smooth u).differentiable (by simp) x).snd
        ((smooth v).differentiable (by simp) x).snd]
    have h := hc x
    unfold planarCurl at h
    linarith
  have hmean : physicalMean (u - v : SmoothField) = 0 := by
    change physicalMean (fun x => (u : Plane → Plane) x - (v : Plane → Plane) x) = 0
    rw [physicalMean_sub _ _ (smooth u).continuous (smooth v).continuous, hm, sub_self]
  have he := PhysicalVorticityUniqueness.eq_zero_of_divergence_curl_mean_zero
    (u - v : SmoothField) (smooth _) (periodic _) hd hcurl hmean
  apply Subtype.ext
  funext x
  exact sub_eq_zero.mp (congrFun he x)

/-- The independently constructed smooth Biot--Savart operation is an actual
left inverse to curl on zero-mean solenoidal physical fields. -/
theorem biot_curl (v : SmoothField)
    (hdiv : ∀ x, divergence (v : Plane → Plane) x = 0)
    (hmean : physicalMean (v : Plane → Plane) = 0) :
    RealBiotSavart.smoothOperator (RealCurl.smoothOperator v) = v := by
  apply eq_of_divergence_curl_mean
  · exact RealCurl.physicalBiot_divergence _ (smooth _) (periodic _)
  · exact hdiv
  · intro x
    have h := RealCurl.physicalBiot_curl (RealCurl.smoothOperator v) (smooth _) (periodic _) x
    rw [curlField_mean_zero] at h
    change planarCurl (RealVorticity.physicalBiot (RealCurl.smoothOperator v)
      (smooth _) (periodic _)) x = ((RealCurl.smoothOperator v : Plane → Plane) x).1
    simpa only [Prod.fst_zero, sub_zero] using h
  · rw [hmean]
    exact RealCurl.physicalBiot_mean_zero _ (smooth _) (periodic _)

end FlowAnalysis.SmoothVelocityHodge
