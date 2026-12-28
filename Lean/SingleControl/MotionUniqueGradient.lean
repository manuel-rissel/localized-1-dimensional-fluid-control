module

public import SingleControl.MotionCurl
public import Boundary.ScalarProduct
public import Boundary.BalanceEquation

/-!
# The wall difference and integration by parts

When two motions have the same physical wall data, their difference has
zero normal trace and the difference of the vorticities has zero trace.
The latter identity extends to H¹ tests by density of restrictions of
smooth functions. It gives the exact curl dissipation of the difference.
-/

@[expose] public noncomputable section

namespace SingleControl.Wall.Kinetic
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open SobolevSpace SobolevSpace.GraphSpace
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane}

def axisMap (i : Fin 2) : ℝ →L[ℝ] Vec :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (unit i)

def axisField (Ω : Set Plane) (i : Fin 2) : Scalar Ω →L[ℝ] H Ω :=
  (axisMap i).compLpL 2 (volume.restrict Ω)

/-- Reassemble the two physical weak derivatives as a single L² vector field. -/
def vectorField (D : Fin 2 → Scalar Ω) : H Ω :=
  axisField Ω 0 (D 0) + axisField Ω 1 (D 1)

theorem vectorField_ae (D : Fin 2 → Scalar Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ i, vectorField D x i = D i x := by
  have ha (i : Fin 2) : ∀ᵐ x ∂volume.restrict Ω, axisField Ω i (D i) x = axisMap i (D i x) :=
    (axisMap i).coeFn_compLpL (D i)
  unfold vectorField
  filter_upwards [Lp.coeFn_add (axisField Ω 0 (D 0)) (axisField Ω 1 (D 1)),ha 0,ha 1]
    with x hx h₀ h₁
  rw [hx, Pi.add_apply,h₀,h₁]
  intro i
  fin_cases i <;> simp [axisMap,unit]

theorem vectorField_memLp {D : Fin 2 → ℝ → Scalar Ω} {μ : Measure ℝ} (hd : ∀ i, MemLp (D i) 2 μ) :
    MemLp (fun t => vectorField (fun i => D i t)) 2 μ :=
  ((hd 0).continuousLinearMap_comp (axisField Ω 0)).add
    ((hd 1).continuousLinearMap_comp (axisField Ω 1))

def Parts (w : Scalar Ω) (G : H Ω) (i : Fin 2) (p : Plane → ℝ) : Prop :=
  (∫ x in Ω, w x * fderiv ℝ p x (axis i)) = -(∫ x in Ω, G x i * p x)

def Interior (w : Scalar Ω) (G : H Ω) : Prop :=
  ∀ (i : Fin 2) (p : Plane → ℝ), ContDiff ℝ ∞ p → HasCompactSupport p →
    tsupport p ⊆ Ω → Parts w G i p

def Ambient (w : Scalar Ω) (G : H Ω) : Prop :=
  ∀ (i : Fin 2) (p : Plane → ℝ), ContDiff ℝ ∞ p → HasCompactSupport p → Parts w G i p

theorem Interior.weak {w : Scalar Ω} {G : H Ω} (hw : Interior w G)
    (ho : IsOpen Ω) (j : Fin 2) :
    HasWeakDerivativeOn (region Ω) [j] (fun x => w (vectorEquiv.symm x))
      (fun x => G (vectorEquiv.symm x) j) := by
  refine ⟨memLp_locallyIntegrableOn_domain
    ((Lp.memLp w).comp_measurePreserving (inverse_volume ho)) (by norm_num),
    memLp_locallyIntegrableOn_domain ((velocity_memLp ho G).eval_piLp j) (by norm_num),?_⟩
  intro φ hφ
  have hφ' : ContDiff ℝ ∞ φ.toFun := φ.contDiff
  have he := hw j (φ.toFun ∘ vectorEquiv) (hφ'.comp vectorEquiv.contDiff)
    (φ.hasCompactSupport.comp_homeomorph vectorEquiv.toHomeomorph) (support_test hφ)
  unfold Parts at he
  simp only [List.length_cons,List.length_nil,zero_add,pow_one,neg_one_mul]
  change (∫ x in region Ω, w (vectorEquiv.symm x) * fderiv ℝ φ.toFun x (unit j)) =
    -(∫ x in region Ω, G (vectorEquiv.symm x) j * φ.toFun x)
  rw [← coord_integral ho,← coord_integral ho]
  simp only [fderiv_comp _ (hφ'.differentiable (by simp) _) (vectorEquiv.differentiable _),
    vectorEquiv.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    e_axis,Function.comp_apply] at he
  simpa only [vectorEquiv.symm_apply_apply] using he

open scoped Sobolev in
private theorem extend_parts (dom : Domain Ω Γ) {w : Scalar Ω} {G : H Ω}
    (hw : Ambient w G) (v : X Ω) (i j : Fin 2) :
    (∫ x in Ω, w x * v.val i.succ x j) = -(∫ x in Ω, G x i * val Ω v x j) := by
  have hgb : SobolevSpace.Boundary.HasContDiffGraphBoundary 2 (region Ω) := dom.graphBoundary
  obtain ⟨atlas,_,_⟩ := hgb.exists_c1ExtensionAtlas (by norm_num)
    (region_open dom.isOpen) (region_bounded dom.bounded)
  obtain ⟨V,hv,hV⟩ := exists_of_weakGradient
    ((velocity_memLp dom.isOpen (val Ω v)).eval_piLp j)
    (componentGradient_mem dom.isOpen v j) (componentGradient_weak dom.isOpen v j)
  obtain ⟨q,hq,hk,ht⟩ := SobolevSpace.Extension.C1.approximation_W1pSpaceOn
    (hΩ := atlas) (by norm_num) V
  let W := (Lp.memLp w).comp_measurePreserving (inverse_volume dom.isOpen)
  let B := (velocity_memLp dom.isOpen G).eval_piLp i
  let D (u : H¹(region Ω)) := u.val (singleDerivIndex 2 i)
  let R (u : H¹(region Ω)) := u.val (baseIndex 2 1)
  let P (u : H¹(region Ω)) := ⟪W.toLp _, D u⟫_ℝ + ⟪B.toLp _, R u⟫_ℝ
  have hc : Continuous P := by
    have hc₁ : Continuous D := (wkpCoordinateCLM (singleDerivIndex 2 i)).continuous
    have hc₂ : Continuous R := (wkpCoordinateCLM (baseIndex 2 1)).continuous
    exact (continuous_const.inner hc₁).add (continuous_const.inner hc₂)
  have he (u : H¹(region Ω)) : P u =
      (∫ x in Ω, w x * D u (vectorEquiv x)) + (∫ x in Ω, G x i * R u (vectorEquiv x)) := by
    unfold P
    rw [L2.inner_def,L2.inner_def,← coord_integral dom.isOpen,← coord_integral dom.isOpen]
    congr 1
    · apply integral_congr_ae
      filter_upwards [(coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp W.coeFn_toLp]
        with x hx
      simpa only [Function.comp_apply,vectorEquiv.symm_apply_apply,Real.inner_apply,mul_comm] using
        congrArg (fun z : ℝ => D u (vectorEquiv x) * z) hx
    · apply integral_congr_ae
      filter_upwards [(coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp B.coeFn_toLp]
        with x hx
      simpa only [Function.comp_apply,vectorEquiv.symm_apply_apply,Real.inner_apply,mul_comm] using
        congrArg (fun z : ℝ => R u (vectorEquiv x) * z) hx
  let A (n : ℕ) : H¹(region Ω) := mkWkpSpaceOnOfContDiff (q n) (hq n) (hk n)
  have hp (n : ℕ) : P (A n) = 0 := by
    have hd := mkWkpSpaceOnOfContDiff_apply_ae (Ω := region Ω) (p := 2)
      (q n) (hq n) (hk n) (singleDerivIndex 2 i)
    rw [singleDerivIndex_toList] at hd
    have hr := mkWkpSpaceOnOfContDiff_apply_ae (Ω := region Ω) (p := 2)
      (q n) (hq n) (hk n) (baseIndex 2 1)
    rw [baseIndex_toList] at hr
    rw [he,add_eq_zero_iff_eq_neg]
    refine Eq.trans ?_ ((hw i (q n ∘ vectorEquiv) ((hq n).comp vectorEquiv.contDiff)
      ((hk n).comp_homeomorph vectorEquiv.toHomeomorph)).trans ?_)
    · apply integral_congr_ae
      filter_upwards [(coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp hd] with x hx
      rw [fderiv_comp _ ((hq n).differentiable (by simp) _) (vectorEquiv.differentiable _),
        vectorEquiv.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,e_axis]
      exact congrArg (w x * ·) hx
    · congr 1
      apply integral_congr_ae
      filter_upwards [(coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp hr] with x hx
      exact congrArg (G x i * ·) hx.symm
  have ht' : Tendsto A atTop (𝓝 V) := tendsto_iff_norm_sub_tendsto_zero.mpr ht
  have hz := tendsto_nhds_unique ((hc.tendsto V).comp ht')
    (tendsto_const_nhds.congr (fun n => (hp n).symm))
  rw [he,add_eq_zero_iff_eq_neg] at hz
  have hD : ⇑(D V) =ᵐ[volume.restrict (region Ω)] fun x =>
      v.val i.succ (vectorEquiv.symm x) j := by
    filter_upwards [wkpGradientCLM_apply_ae V,hV] with x hx he'
    exact (hx i).symm.trans (congrArg (fun z : Vec => z i) he')
  refine Eq.trans (integral_congr_ae ?_) (hz.trans ?_)
  · filter_upwards [(coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp hD] with x hx
    simpa only [Function.comp_apply,vectorEquiv.symm_apply_apply] using congrArg (w x * ·) hx.symm
  · congr 1
    apply integral_congr_ae
    filter_upwards [(coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp hv] with x hx
    simp only [Function.comp_apply,vectorEquiv.symm_apply_apply] at hx
    exact congrArg (G x i * ·) hx

theorem Ambient.power {w : Scalar Ω} {G : H Ω} (hw : Ambient w G)
    (dom : Domain Ω Γ) (v : X Ω) (hv : curl Ω v = w) :
    ⟪turnField Ω (val Ω v),G⟫_ℝ = ‖w‖^2 := by
  have hi (i j : Fin 2) : IntegrableOn (fun x => G x i * val Ω v x j) Ω :=
    ((Lp.memLp G).eval_piLp i).integrable_mul ((Lp.memLp (val Ω v)).eval_piLp j)
  have hj (i j : Fin 2) : IntegrableOn (fun x => w x * v.val i.succ x j) Ω :=
    (Lp.memLp w).integrable_mul ((Lp.memLp (v.val i.succ)).eval_piLp j)
  calc
    _ = (∫ x in Ω, G x 1 * val Ω v x 0) - (∫ x in Ω, G x 0 * val Ω v x 1) := by
      rw [L2.inner_def,← integral_sub (hi 1 0) (hi 0 1)]
      apply integral_congr_ae
      filter_upwards [turnField_ae (val Ω v)] with x hx
      rw [hx]
      simp [PiLp.inner_apply,Fin.sum_univ_two]
      ring
    _ = (∫ x in Ω, w x * v.val (0:Fin 2).succ x 1) -
        (∫ x in Ω, w x * v.val (1:Fin 2).succ x 0) := by
      rw [extend_parts dom hw v 0 1,extend_parts dom hw v 1 0,neg_sub_neg]
    _ = _ := by
      rw [← integral_sub (hj 0 1) (hj 1 0),← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(curl_agrees _ _).mpr hv] with x hx
      rw [← mul_sub,Real.inner_apply]
      exact congrArg (w x * ·) hx.symm

end SingleControl.Wall.Kinetic
