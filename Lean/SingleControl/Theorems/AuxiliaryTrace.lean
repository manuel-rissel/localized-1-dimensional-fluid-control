module

public import SingleControl.Theorems.AuxiliaryJoint
public import FlowAnalysis.GlobalVectorCalculus

/-! # Preservation of the solenoidal and homogeneous Lions conditions -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior.SmoothReturn
open FlowAnalysis.PhysicalStress (directional divergence)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped ContDiff

variable {D : ℝ → Plane → Plane} {s t : ℝ} {x : Plane}

theorem component_integral (hd : Smooth D) (hst : s ≤ t)
    (L : Plane →L[ℝ] ℝ) (x : Plane) :
    L (primitive D s t x) = ∫ r in Icc s t, L (D r x) := by
  have hc : Continuous (fun r => D r x) :=
    hd.continuous.comp (continuous_id.prodMk continuous_const)
  rw [primitive_eq D hst, L.integral_comp_comm hc.integrableOn_Icc]

theorem directional_integral (hd : Smooth D) (hst : s ≤ t)
    (L : Plane →L[ℝ] ℝ) (v x : Plane) :
    directional (L ∘ primitive D s t) v x =
      ∫ r in Icc s t, directional (L ∘ D r) v x := by
  have he : L ∘ primitive D s t = fun y => ∫ r in Icc s t, L (D r y) :=
    funext (component_integral hd hst L)
  rw [he]
  have h := iterated_integral (K := Icc s t) isCompact_Icc
    (L.contDiff.comp (swap_smooth hd)) 1 x (fun _ => v)
  simp only [iteratedFDeriv_one_apply] at h
  exact h

theorem curl_zero (hd : Smooth D) (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, planarCurl (D r) x = 0) :
    planarCurl (primitive D s t) x = 0 := by
  apply sub_eq_zero.mpr
  refine (directional_integral hd hst (ContinuousLinearMap.snd ℝ ℝ ℝ) (1,0) x).trans ?_
  refine Eq.trans ?_ (directional_integral hd hst (ContinuousLinearMap.fst ℝ ℝ ℝ) (0,1) x).symm
  exact setIntegral_congr_fun measurableSet_Icc fun r hr => sub_eq_zero.mp (h r hr)

theorem divergence_zero (hd : Smooth D) (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, divergence (D r) x = 0) :
    divergence (primitive D s t) x = 0 := by
  apply eq_neg_iff_add_eq_zero.mp
  refine (directional_integral hd hst (ContinuousLinearMap.fst ℝ ℝ ℝ) (1,0) x).trans ?_
  refine Eq.trans ?_ (congrArg Neg.neg
    (directional_integral hd hst (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,1) x)).symm
  rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Icc fun r hr => eq_neg_iff_add_eq_zero.mpr (h r hr)

theorem trace_zero (hd : Smooth D) (hst : s ≤ t) (L : Plane →L[ℝ] ℝ)
    (h : ∀ r ∈ Icc s t, L (D r x) = 0) : L (primitive D s t x) = 0 := by
  rw [component_integral hd hst L]
  exact (setIntegral_congr_fun measurableSet_Icc h).trans (by simp)

theorem curl_support (hd : Smooth D) (hst : s ≤ t) {K : Set Plane} (hk : IsClosed K)
    (h : ∀ r ∈ Icc s t, tsupport (planarCurl (D r)) ⊆ K) :
    tsupport (planarCurl (primitive D s t)) ⊆ K := by
  refine closure_minimal (fun x hx => ?_) hk
  by_contra hn
  exact hx (curl_zero hd hst fun r hr =>
    image_eq_zero_of_notMem_tsupport fun h' => hn (h r hr h'))

end SingleControl.Theorems.Auxiliary
