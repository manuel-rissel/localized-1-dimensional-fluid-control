module
public import Boundary.TraceDivergence
public import Boundary.SquareGraph
public import Boundary.WeakResidual

/-!
# The curl of the quadratic stress

A compact interior test times one velocity component is a valid
Dirichlet test for the weak derivative of any other component. Sum the
resulting product identities after subtracting the isotropic part of
the stress. The trace term vanishes because the rotated gradient is
solenoidal. Only the divergence inside the fluid enters this argument.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace
open scoped InnerProductSpace

variable {Ω Γ : Set Plane}

namespace CurlStress
open scoped Sobolev ContDiff

private def v (u : H1 Ω) (j : Fin 2) (x : Vec) : ℝ := u.val 0 (vectorEquiv.symm x) j

private def D (u : H1 Ω) (j : Fin 2) (x : Vec) : Vec :=
  WithLp.toLp 2 (fun i : Fin 2 => u.val i.succ (vectorEquiv.symm x) j)

omit spatialPair in
private theorem weak (ho : IsOpen Ω) (u : H1 Ω) (j : Fin 2) :
    ∃ U : H¹(region Ω), baseRepresentative U =ᵐ[volume.restrict (region Ω)] v u j ∧
      (∇ U : Vec → Vec) =ᵐ[volume.restrict (region Ω)] D u j := by
  have hv : MemLp (v u j) 2 (volume.restrict (region Ω)) :=
    (velocity_memLp ho (u.val 0)).eval_piLp j
  have hd : MemLp (D u j) 2 (volume.restrict (region Ω)) :=
    MemLp.of_eval_piLp fun i => (velocity_memLp ho (u.val i.succ)).eval_piLp j
  apply exists_of_weakGradient hv hd
  intro i
  refine ⟨memLp_locallyIntegrableOn_domain hv (by norm_num),
    memLp_locallyIntegrableOn_domain (hd.eval_piLp i) (by norm_num),?_⟩
  intro φ hφ
  let p := φ.toFun ∘ vectorEquiv
  let e : Plane → Vec := fun _ => unit j
  have hφu : ContDiff ℝ ∞ φ.toFun := φ.contDiff
  have hp : ContDiff ℝ ∞ p := hφu.comp vectorEquiv.contDiff
  have hk : HasCompactSupport p := φ.hasCompactSupport.comp_homeomorph vectorEquiv.toHomeomorph
  have H := (mem_H1_iff Ω u.val).mp u.property (p • e) (hp.smul contDiff_const)
    hk.smul_right ((tsupport_smul_subset_left p e).trans (support_test hφ)) i
  have he (x : Plane) : fderiv ℝ (p • e) x (axis i) =
      fderiv ℝ φ.toFun (vectorEquiv x) (unit i) • unit j := by
    have ha : fderiv ℝ (p • e) x (axis i) = fderiv ℝ p x (axis i) • unit j :=
      congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
        ((hp.differentiable (by simp) x).hasFDerivAt.smul_const (unit j)).fderiv
    rw [ha]
    unfold p
    rw [fderiv_comp _ (hφu.differentiable (by simp) _) (vectorEquiv.differentiable _),
      vectorEquiv.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,e_axis]
  simp only [List.length_cons,List.length_nil,zero_add,pow_one,neg_one_mul]
  change (∫ x in region Ω, v u j x * fderiv ℝ φ.toFun x (unit i)) =
    -(∫ x in region Ω, D u j x i * φ.toFun x)
  rw [← coord_integral ho,← coord_integral ho]
  rw [← add_eq_zero_iff_eq_neg,add_comm,add_eq_zero_iff_eq_neg] at H
  simp only [he] at H
  simpa [v,D,e,p,unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm] using H

private def Cancels (Ω : Set Plane) (f : Plane → ℝ) : Prop :=
  IntegrableOn f Ω ∧ (∫ x in Ω, f x) = 0

omit spatialPair in
private theorem Cancels.add {f g : Plane → ℝ} (h : Cancels Ω f) (k : Cancels Ω g) :
    Cancels Ω (f + g) := by
  exact ⟨h.1.add k.1,by simp only [Pi.add_apply]; rw [integral_add h.1 k.1,h.2,k.2,zero_add]⟩

omit spatialPair in
private theorem Cancels.sub {f g : Plane → ℝ} (h : Cancels Ω f) (k : Cancels Ω g) :
    Cancels Ω (f - g) := by
  exact ⟨h.1.sub k.1,by simp only [Pi.sub_apply]; rw [integral_sub h.1 k.1,h.2,k.2,sub_zero]⟩

omit spatialPair in
private theorem Cancels.half {f : Plane → ℝ} (h : Cancels Ω f) :
    Cancels Ω (fun x => f x / 2) := by
  exact ⟨h.1.div_const _,by rw [integral_div,h.2,zero_div]⟩

private def term (u : H1 Ω) (i j k : Fin 2) (q : Plane → ℝ) (x : Plane) : ℝ :=
  u.val 0 x j * (q x * u.val i.succ x k + fderiv ℝ q x (axis i) * u.val 0 x k) +
    u.val i.succ x j * (q x * u.val 0 x k)

omit spatialPair in
private theorem product (ho : IsOpen Ω) (u : H1 Ω) (i j k : Fin 2)
    {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    Cancels Ω (term u i j k q) := by
  obtain ⟨U,hU,hDU⟩ := weak ho u j
  obtain ⟨V,hV,hDV⟩ := weak ho u k
  let φ : TestFunctionOn 2 (region Ω) :=
    ⟨⟨q ∘ vectorEquiv.symm,hq.comp vectorEquiv.symm.contDiff,
      hk.comp_homeomorph vectorEquiv.symm.toHomeomorph,subset_univ _⟩,test_support hs⟩
  let W : H¹₀(region Ω) := ⟨cutoffCLM φ.1 V,cutoffCLM_mem_H10 (region_open ho) φ.1 φ.2 V⟩
  let f := U.val (baseIndex 2 1)
  let g := U.val (singleDerivIndex 2 i)
  have hdU : ⇑g =ᵐ[volume.restrict (region Ω)] fun x => D u j x i := by
    filter_upwards [wkpGradientCLM_apply_ae U,hDU] with x hx he
    exact (hx i).symm.trans (congrArg (fun z : Vec => z i) he)
  have hdV : ⇑(V.val (singleDerivIndex 2 i)) =ᵐ[volume.restrict (region Ω)]
      fun x => D u k x i := by
    filter_upwards [wkpGradientCLM_apply_ae V,hDV] with x hx he
    exact (hx i).symm.trans (congrArg (fun z : Vec => z i) he)
  have hparts := weakDerivative_integrationByParts_H10 i f g
    (U.property.hasWeakDerivativeOn_list [i] (by simp)) W
  let R := fun x => ⟪f x,derivCoordCLM i W x⟫_ℝ + ⟪g x,baseCoordCLM W x⟫_ℝ
  have h₁ := L2.integrable_inner (𝕜 := ℝ) f (derivCoordCLM i W)
  have h₂ := L2.integrable_inner (𝕜 := ℝ) g (baseCoordCLM W)
  have hr : IntegrableOn R (region Ω) := h₁.add h₂
  have hz : (∫ x in region Ω, R x) = 0 := by
    unfold R
    rw [integral_add h₁ h₂,← L2.inner_def,← L2.inner_def,hparts,neg_add_cancel]
  have hv : ⇑(V.val (baseIndex 2 1)) =ᵐ[volume.restrict (region Ω)] v u k := hV
  have hf : ⇑f =ᵐ[volume.restrict (region Ω)] v u j := hU
  have hb : ⇑(baseCoordCLM W) =ᵐ[volume.restrict (region Ω)] fun x =>
      φ.1.toFun x * V.val (baseIndex 2 1) x := cutoffCLM_base_apply_ae φ.1 V
  have hd : ⇑(derivCoordCLM i W) =ᵐ[volume.restrict (region Ω)] fun x =>
      φ.1.toFun x * V.val (singleDerivIndex 2 i) x +
        fderiv ℝ φ.1.toFun x (unit i) * V.val (baseIndex 2 1) x :=
    cutoffCLM_singleDeriv_apply_ae φ.1 V i
  have he : R ∘ vectorEquiv =ᵐ[volume.restrict Ω] term u i j k q := by
    have h := (coord_volume ho).quasiMeasurePreserving
    filter_upwards [h.ae_eq_comp hf,h.ae_eq_comp hdU,h.ae_eq_comp hv,
      h.ae_eq_comp hdV,h.ae_eq_comp hb,h.ae_eq_comp hd] with x hf' hg' hv' hdv hb' hd'
    simp only [Function.comp_apply] at hf' hg' hv' hdv hb' hd' ⊢
    unfold R
    rw [hf',hg',hb',hd',hv',hdv]
    simp [φ,term,v,D,deriv_pull hq,mul_comm]
  refine ⟨((coord_volume ho).integrable_comp_of_integrable hr).congr he,?_⟩
  rw [← integral_congr_ae he]
  rw [← coord_integral ho] at hz
  exact hz

private def projected (u : H1 Ω) (φ : Plane → Vec) (i j k l : Fin 2) : Plane → ℝ :=
  term u i j k (fun x => φ x l)

omit spatialPair in
private theorem projected_zero (ho : IsOpen Ω) (u : H1 Ω) {φ : Plane → Vec}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (i j k l : Fin 2) : Cancels Ω (projected u φ i j k l) := by
  let L : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) l
  exact product ho u i j k (L.contDiff.comp hφ) (hk.comp_left (map_zero L))
    ((tsupport_comp_subset (map_zero L) _).trans hs)

/-- Subtract half the trace of the quadratic tensor in each row. -/
private def row (u : H1 Ω) (φ : Plane → Vec) (i : Fin 2) :=
  projected u φ i i 0 0 + projected u φ i i 1 1 -
    (fun x => (projected u φ i 0 0 i x + projected u φ i 1 1 i x) / 2)

omit spatialPair in
private theorem row_zero (ho : IsOpen Ω) (u : H1 Ω) {φ : Plane → Vec}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (i : Fin 2) : Cancels Ω (row u φ i) := by
  have H := projected_zero ho u hφ hk hs i
  exact ((H i 0 0).add (H i 1 1)).sub ((H 0 0 i).add (H 1 1 i)).half

private def stress (u : H1 Ω) (φ : Plane → Vec) (i : Fin 2) (x : Plane) : ℝ :=
  u.val 0 x i * ⟪u.val 0 x,fderiv ℝ φ x (axis i)⟫_ℝ

omit spatialPair in
private theorem stress_integrable (u : H1 Ω) {φ : Plane → Vec}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (i : Fin 2) :
    IntegrableOn (stress u φ i) Ω := by
  obtain ⟨M,_,hm⟩ := Free.multiplier Ω i
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hk.fderiv_apply ℝ (axis i))
  apply (L2.integrable_inner (𝕜 := ℝ) (u.val 0) (M (u.val 0))).congr
  filter_upwards [hm (u.val 0)] with x hx
  rw [hx,real_inner_smul_right]
  rfl

set_option maxHeartbeats 1200000 in
omit spatialPair in
private theorem row_sum (u : H1 Ω) {φ : Plane → Vec} (hφ : ContDiff ℝ ∞ φ)
    (x : Plane) (hu : u.val 1 x 0 + u.val 2 x 1 = 0) (hd : divergence φ x = 0)
    (g : Vec) (he : φ x = turn g) :
    (row u φ 0 + row u φ 1) x = stress u φ 0 x + stress u φ 1 x +
      ⟪g, (u.val 1 x 1 - u.val 2 x 0) • u.val 0 x⟫_ℝ := by
  have d (i j : Fin 2) : fderiv ℝ (fun y => φ y j) x (axis i) =
      fderiv ℝ φ x (axis i) j := by
    let L : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) j
    change fderiv ℝ (L ∘ φ) x (axis i) = _
    rw [fderiv_comp x L.differentiableAt (hφ.differentiable (by simp) x),L.fderiv]
    rfl
  rw [divergence,Fin.sum_univ_two] at hd
  simp only [row,projected,term,Pi.add_apply,Pi.sub_apply,d,he,turn_zero,turn_one,
    show (0:Fin 2).succ = 1 from rfl,show (1:Fin 2).succ = 2 from rfl,
    stress,PiLp.smul_apply,smul_eq_mul,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  rw [eq_neg_of_add_eq_zero_left hd,eq_neg_of_add_eq_zero_left hu]
  ring

end CurlStress

open CurlStress in
theorem curl_stress {c : Chart Ω Γ} {a d : ℝ} (h : Domain Ω Γ) (u : H1 Ω)
    (hu : NormalTrace c a d (u.val 0)) {ω : Scalar Ω} (hw : IsCurl u ω) (P : H Ω)
    (hp : ∀ᵐ x ∂volume.restrict Ω, P x = ω x • (u.val 0) x) (q : TestSpace Ω) :
    stressPair (u.val 0) (u.val 0) (fun x => turn (gradient (representative Ω q) x)) =
      -⟪testGrad Ω q,P⟫_ℝ := by
  obtain ⟨hq,hk,hs,_⟩ := representative_represents q
  let φ := turn ∘ gradient (representative Ω q)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := turn.contDiff.comp (smooth_gradient hq)
  have hk' : HasCompactSupport φ := (compact_gradient hk).comp_left (map_zero turn)
  have hs' : tsupport φ ⊆ Ω := by
    apply (tsupport_comp_subset (map_zero turn) _).trans
    apply (tsupport_add _ _).trans
    exact union_subset ((tsupport_smul_subset_left _ _).trans
      ((tsupport_fderiv_apply_subset ℝ (1,0)).trans hs))
      ((tsupport_smul_subset_left _ _).trans ((tsupport_fderiv_apply_subset ℝ (0,1)).trans hs))
  have hr := row_zero h.isOpen u hφ hk' hs'
  have hi := stress_integrable u hφ hk'
  have ht : ⇑(testGrad Ω q) =ᵐ[volume.restrict Ω] gradient (representative Ω q) :=
    gradTest_ae Ω _ hq hk
  change stressPair (u.val 0) (u.val 0) φ = _
  rw [stressPair,Fin.sum_univ_two,L2.inner_def,← add_eq_zero_iff_eq_neg]
  change (∫ x in Ω, stress u φ 0 x) + (∫ x in Ω, stress u φ 1 x) +
    (∫ x in Ω, ⟪testGrad Ω q x,P x⟫_ℝ) = 0
  rw [← integral_add (hi 0) (hi 1),
    ← integral_add ((hi 0).fun_add (hi 1)) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  refine Eq.trans (integral_congr_ae ?_) (((hr 0).add (hr 1)).2)
  filter_upwards [trace_divergence h u hu,hw,hp,ht] with x hx hω hP ht'
  rw [ht',hP,hω]
  exact (row_sum u hφ x hx (divergence_turn_gradient hq x) _ rfl).symm

end LocalizedBoundary
