module
public import Boundary.TraceDivergence
public import Boundary.SquareGraph
public import Boundary.WeakResidual
public import SingleControl.Wall
public import Boundary.CurlViscous
public import Boundary.BackgroundPair
public import Planar.ArcProof.Placement
public import Boundary.TimeIncrement
public import Boundary.WeakLaplacian

/-!
# The vorticity equation for an arbitrary physical wall motion

Adapt the interior product and commutation arguments of Boundary.CurlStress
and Boundary.CurlViscous to the given weak derivatives. The product of
vorticity and velocity only needs to be integrable against a test gradient.
-/
@[expose] public noncomputable section


namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace
open scoped InnerProductSpace

variable {Ω Γ : Set Plane}

namespace MotionCurl
open scoped Sobolev ContDiff

private def v (u : H1 Ω) (j : Fin 2) (x : Vec) : ℝ := u.val 0 (vectorEquiv.symm x) j

private def D (u : H1 Ω) (j : Fin 2) (x : Vec) : Vec :=
  WithLp.toLp 2 (fun i : Fin 2 => u.val i.succ (vectorEquiv.symm x) j)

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

private theorem Cancels.add {f g : Plane → ℝ} (h : Cancels Ω f) (k : Cancels Ω g) :
    Cancels Ω (f + g) := by
  exact ⟨h.1.add k.1,by simp only [Pi.add_apply]; rw [integral_add h.1 k.1,h.2,k.2,zero_add]⟩

private theorem Cancels.sub {f g : Plane → ℝ} (h : Cancels Ω f) (k : Cancels Ω g) :
    Cancels Ω (f - g) := by
  exact ⟨h.1.sub k.1,by simp only [Pi.sub_apply]; rw [integral_sub h.1 k.1,h.2,k.2,sub_zero]⟩

private theorem Cancels.half {f : Plane → ℝ} (h : Cancels Ω f) :
    Cancels Ω (fun x => f x / 2) := by
  exact ⟨h.1.div_const _,by rw [integral_div,h.2,zero_div]⟩

private def term (u : H1 Ω) (i j k : Fin 2) (q : Plane → ℝ) (x : Plane) : ℝ :=
  u.val 0 x j * (q x * u.val i.succ x k + fderiv ℝ q x (axis i) * u.val 0 x k) +
    u.val i.succ x j * (q x * u.val 0 x k)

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

private theorem row_zero (ho : IsOpen Ω) (u : H1 Ω) {φ : Plane → Vec}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (i : Fin 2) : Cancels Ω (row u φ i) := by
  have H := projected_zero ho u hφ hk hs i
  exact ((H i 0 0).add (H i 1 1)).sub ((H 0 0 i).add (H 1 1 i)).half

private def stress (u : H1 Ω) (φ : Plane → Vec) (i : Fin 2) (x : Plane) : ℝ :=
  u.val 0 x i * ⟪u.val 0 x,fderiv ℝ φ x (axis i)⟫_ℝ

private theorem stress_integrable (u : H1 Ω) {φ : Plane → Vec}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (i : Fin 2) :
    IntegrableOn (stress u φ i) Ω := by
  obtain ⟨M,_,hm⟩ := Free.multiplier Ω i
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hk.fderiv_apply ℝ (axis i))
  apply (L2.integrable_inner (𝕜 := ℝ) (u.val 0) (M (u.val 0))).congr
  filter_upwards [hm (u.val 0)] with x hx
  rw [hx,real_inner_smul_right]
  rfl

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
  generalize u.val 0 x 0 = a
  generalize u.val 0 x 1 = b
  generalize u.val 1 x 1 = c
  generalize u.val 2 x 0 = e
  generalize u.val 2 x 1 = f
  generalize fderiv ℝ φ x (axis 0) 1 = p
  generalize fderiv ℝ φ x (axis 1) 0 = q
  generalize fderiv ℝ φ x (axis 1) 1 = r
  ring


end MotionCurl
namespace MotionCurl

theorem stress_test (h : Domain Ω Γ) (u : H1 Ω)
    (hu : ∀ᵐ x ∂volume.restrict Ω, u.val 1 x 0 + u.val 2 x 1 = 0)
    {ω : Scalar Ω} (hw : IsCurl u ω) (q : TestSpace Ω) :
    IntegrableOn (fun x => ⟪testGrad Ω q x,ω x • u.val 0 x⟫_ℝ) Ω ∧
    stressPair (u.val 0) (u.val 0) (turn ∘ gradient (representative Ω q)) =
      -(∫ x in Ω, ⟪testGrad Ω q x,ω x • u.val 0 x⟫_ℝ) := by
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
  let P := fun x => ⟪testGrad Ω q x,ω x • u.val 0 x⟫_ℝ
  have ae : P =ᵐ[volume.restrict Ω] ((row u φ 0 + row u φ 1) - (stress u φ 0 + stress u φ 1)) := by
    filter_upwards [hu,hw,ht] with x hx hω ht'
    change ⟪testGrad Ω q x,ω x • u.val 0 x⟫_ℝ =
      (row u φ 0 + row u φ 1) x - (stress u φ 0 x + stress u φ 1 x)
    rw [ht',hω,row_sum u hφ x hx (divergence_turn_gradient hq x) _ rfl,add_sub_cancel_left]
  have hc := (hr 0).add (hr 1)
  have hi' := (hi 0).add (hi 1)
  refine ⟨(hc.1.sub hi').congr ae.symm, ?_⟩
  change stressPair (u.val 0) (u.val 0) φ = -(∫ x in Ω, P x)
  rw [stressPair,Fin.sum_univ_two, integral_congr_ae ae]
  simp only [Pi.sub_apply]
  rw [integral_sub hc.1 hi',hc.2,zero_sub,neg_neg]
  simp only [Pi.add_apply]
  exact (integral_add (hi 0) (hi 1)).symm


variable {ω : Scalar Ω} {p : Plane → ℝ}

private def partialTest (i : Fin 2) (p : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ p x (axis i)

private theorem partial_smooth (hp : ContDiff ℝ (⊤ : ℕ∞) p) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (partialTest i p) :=
  (hp.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partial_mem (hp : ContDiff ℝ (⊤ : ℕ∞) p) (k : HasCompactSupport p)
    (i : Fin 2) : MemLp (partialTest i p) 2 (volume.restrict Ω) :=
  (partial_smooth hp i).continuous.memLp_of_hasCompactSupport (k.fderiv_apply ℝ _)

private theorem partial_unit (hp : ContDiff ℝ (⊤ : ℕ∞) p) (i j : Fin 2) (x : Plane) :
    fderiv ℝ (fun y => p y • unit j) x (axis i) = partialTest i p x • unit j :=
  congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
    ((hp.differentiable (by simp) x).hasFDerivAt.smul_const (unit j)).fderiv

private theorem integrable_component (v : H Ω) (i : Fin 2)
    (hp : MemLp p 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => v x i * p x) Ω :=
  ((Lp.memLp v).eval_piLp i).integrable_mul hp

private theorem curl_integral (u : H1 Ω) (hw : IsCurl u ω)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (k : HasCompactSupport p) (hs : tsupport p ⊆ Ω) :
    forcePair (u.val 0) (turn ∘ gradient p) = -(∫ x in Ω, ω x * p x) := by
  have hm : MemLp p 2 (volume.restrict Ω) := hp.continuous.memLp_of_hasCompactSupport k
  have hj (i j : Fin 2) :
      (∫ x in Ω, u.val i.succ x j * p x) =
        -(∫ x in Ω, u.val 0 x j * partialTest i p x) := by
    have h := (mem_H1_iff Ω u.val).mp u.property (fun y => p y • unit j)
      (hp.smul contDiff_const) (k.smul_right (f' := fun _ => unit j))
      ((tsupport_smul_subset_left p (fun _ => unit j)).trans hs) i
    simp only [partial_unit hp] at h
    simpa [unit,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_comm] using h
  have he : (∫ x in Ω, ω x * p x) =
      (∫ x in Ω, u.val 1 x 1 * p x) - (∫ x in Ω, u.val 2 x 0 * p x) := by
    rw [← integral_sub (integrable_component (u.val 1) 1 hm)
      (integrable_component (u.val 2) 0 hm)]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx,sub_mul]
  rw [he,show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,hj,hj,neg_sub_neg,neg_sub,
    ← integral_sub (integrable_component (u.val 0) 1 (partial_mem hp k 0))
      (integrable_component (u.val 0) 0 (partial_mem hp k 1))]
  apply integral_congr_ae
  filter_upwards with x
  simp [PiLp.inner_apply,Fin.sum_univ_two,partialTest,axis]
  ring

private theorem partial_turn (hp : ContDiff ℝ (⊤ : ℕ∞) p) (i : Fin 2) (x : Plane) :
    fderiv ℝ (turn ∘ gradient p) x (axis i) = turn (gradient (partialTest i p) x) := by
  have hs := (hp.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have h := (hp.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have hd : fderiv ℝ (gradient p) x = gradMap.comp (fderiv ℝ (fderiv ℝ p) x) :=
    (gradMap.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  have he : fderiv ℝ (partialTest i p) x = fderiv ℝ (fderiv ℝ p) x (axis i) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [show fderiv ℝ (partialTest i p) x = _ from
      (h.hasFDerivAt.clm_apply (hasFDerivAt_const (axis i) x)).fderiv]
    simpa using hs v (axis i)
  rw [fderiv_comp x turn.differentiableAt ((smooth_gradient hp).differentiable (by simp) x),
    turn.fderiv,hd]
  change turn (gradMap _) = turn (gradMap (fderiv ℝ (partialTest i p) x))
  rw [he]
  rfl

private theorem curl_derivative (u : H1 Ω) (hw : IsCurl u ω)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (k : HasCompactSupport p) (hs : tsupport p ⊆ Ω)
    (i : Fin 2) :
    (∫ x in Ω, ⟪u.val i.succ x,turn (gradient p x)⟫_ℝ) =
      ∫ x in Ω, ω x * partialTest i p x := by
  have hs' : tsupport (turn ∘ gradient p) ⊆ Ω :=
    (tsupport_comp_subset (map_zero turn) (gradient p)).trans
      ((tsupport_comp_subset (map_zero gradMap) (fderiv ℝ p)).trans
        ((tsupport_fderiv_subset ℝ).trans hs))
  have h := (mem_H1_iff Ω u.val).mp u.property (turn ∘ gradient p)
    (turn.contDiff.comp (smooth_gradient hp)) ((compact_gradient k).comp_left (map_zero turn))
    hs' i
  simp only [partial_turn hp i, Function.comp_apply] at h
  refine (Eq.trans ?_ h).trans ?_
  · apply integral_congr_ae
    filter_upwards with x using real_inner_comm _ _
  have hc := curl_integral u hw (partial_smooth hp i) (k.fderiv_apply ℝ (axis i))
    ((tsupport_fderiv_apply_subset ℝ (axis i)).trans hs)
  refine Eq.trans (congrArg Neg.neg ?_) ((congrArg Neg.neg hc).trans (neg_neg _))
  apply integral_congr_ae
  filter_upwards with x using real_inner_comm _ _


theorem viscous_test (u : H1 Ω) (hw : IsCurl u ω)
    (D : Fin 2 → Scalar Ω)
    (hD : ∀ (i : Fin 2) (ψ : Plane → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω →
      (∫ x in Ω, ω x * fderiv ℝ ψ x (axis i) + D i x * ψ x) = 0)
    (q : TestSpace Ω) :
    viscousPair u.val (turn ∘ gradient (representative Ω q)) =
      -∑ i : Fin 2, (∫ x in Ω, D i x * fderiv ℝ (representative Ω q) x (axis i)) := by
  obtain ⟨hp,k,hs,_⟩ := representative_represents q
  let p := representative Ω q
  have h (i : Fin 2) : (∫ x in Ω,
      ⟪u.val i.succ x,fderiv ℝ (turn ∘ gradient p) x (axis i)⟫_ℝ) =
      -(∫ x in Ω, D i x * partialTest i p x) := by
    simp only [p, partial_turn hp i]
    have hk : HasCompactSupport (partialTest i p) := k.fderiv_apply ℝ (axis i)
    have hu : tsupport (partialTest i p) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ (axis i)).trans hs
    refine (curl_derivative u hw (partial_smooth hp i) hk hu i).trans ?_
    have hh := hD i _ (partial_smooth hp i) hk hu
    have hi := (Lp.memLp ω).integrable_mul (partial_mem (partial_smooth hp i) hk i)
    have hj := (Lp.memLp (D i)).integrable_mul (partial_mem (Ω := Ω) hp k i)
    exact add_eq_zero_iff_eq_neg.mp ((integral_add hi hj).symm.trans hh)
  rw [viscousPair,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem turn_force (v : H Ω) (q : TestSpace Ω) :
    forcePair v (turn ∘ gradient (representative Ω q)) = -⟪testGrad Ω q,turnField Ω v⟫_ℝ := by
  rw [forcePair,L2.inner_def,←integral_neg]
  have hr := representative_represents q
  have hg : ⇑(testGrad Ω q) =ᵐ[volume.restrict Ω] gradient (representative Ω q) :=
    gradTest_ae Ω _ hr.1 hr.2.1
  apply integral_congr_ae
  filter_upwards [hg,turnField_ae v] with y hy hv
  rw [hy,hv,Function.comp_apply,inner_turn,real_inner_comm]


end MotionCurl
end LocalizedBoundary

namespace SingleControl.Wall.Motion
open LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.MotionCurl
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}
  {ν T : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ} (m : Motion p φ ν T F α)

private theorem interior_zero (dom : Domain Ω Γ) {q : Plane → ℝ} (hs : tsupport q ⊆ Ω)
    {y : ℝ} (hy : y ∈ Planar.ArcControl.region c) : q (c.ξ y) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hx
  have hw := c.frontier_mem dom ((union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self) hy)
  exact hw.2 (dom.isOpen.interior_eq.symm ▸ hs hx)

theorem divergence_free (dom : Domain Ω Γ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∀ᵐ x ∂volume.restrict Ω, (m.u t).val 1 x 0 + (m.u t).val 2 x 1 = 0 := by
  have hz := Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  refine Filter.EventuallyEq.trans (f := fun x => (m.u t).val 1 x 0 + (m.u t).val 2 x 1)
    (laplacian_ae dom.isOpen (m.u t) 0 ?_) hz
  intro q hq hk hs
  have hi : (∫ x in Ω, q x * (0 : Scalar Ω) x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    rw [hx,Pi.zero_apply,mul_zero]
  rw [gradTest,inner_ofTest,m.value t ht,m.normal t (Ioc_subset_Icc_self ht) q hq hk,hi,neg_zero]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  rw [interior_zero dom hs hy,zero_mul]


/-- The scalar flux against an interior test. All fields come from the supplied motion. -/
def curlFlux (q : TestSpace Ω) (t : ℝ) : ℝ :=
  (∫ x in Ω, ⟪testGrad Ω q x,m.vort t x • m.U t x⟫_ℝ) -
    ν * (∑ i : Fin 2, (∫ x in Ω,
      m.Dvort i t x * fderiv ℝ (representative Ω q) x (axis i))) +
    ⟪testGrad Ω q,turnField Ω (F t)⟫_ℝ

theorem transport_integrable (dom : Domain Ω Γ) (q : TestSpace Ω)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntegrableOn (fun x => ⟪testGrad Ω q x,m.vort t x • m.U t x⟫_ℝ) Ω := by
  rw [← m.value t ht]
  exact (stress_test dom _ (m.divergence_free dom ht) (m.curl t ht) q).1

theorem diffusion_integrable (q : TestSpace Ω) (t : ℝ) (i : Fin 2) :
    IntegrableOn (fun x => m.Dvort i t x * fderiv ℝ (representative Ω q) x (axis i)) Ω := by
  obtain ⟨hq,hk,_⟩ := representative_represents q
  exact (Lp.memLp _).integrable_mul (LocalizedBoundary.MotionCurl.partial_mem hq hk i)

private def rotated (q : TestSpace Ω) := turn ∘ gradient (representative Ω q)

private theorem rotated_test (q : TestSpace Ω) :
    ContDiff ℝ ∞ (rotated q) ∧ HasCompactSupport (rotated q) ∧
    tsupport (rotated q) ⊆ Ω ∧ ∀ x, divergence (rotated q) x = 0 := by
  obtain ⟨hp,k,hs,_⟩ := representative_represents q
  refine ⟨turn.contDiff.comp (smooth_gradient hp),
    (compact_gradient k).comp_left (map_zero turn),?_,divergence_turn_gradient hp⟩
  apply (tsupport_comp_subset (map_zero turn) _).trans
  change tsupport (gradMap ∘ fderiv ℝ (representative Ω q)) ⊆ Ω
  exact (tsupport_comp_subset (map_zero gradMap) _).trans ((tsupport_fderiv_subset ℝ).trans hs)

private theorem curl_residual (dom : Domain Ω Γ) (q : TestSpace Ω) (χ : ℝ → ℝ) :
    (fun t => deriv χ t * ⟪q.val,m.vort t⟫_ℝ + χ t * m.curlFlux q t) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t => ∫ x in Ω, residual ν (m.U t) (m.u t) (F t) (rotated q) χ t x := by
  obtain ⟨hφ,hk,_,_⟩ := rotated_test q
  filter_upwards [ae_restrict_mem measurableSet_Ioo,m.vorticity] with t ht hD
  have ht' := Ioo_subset_Ioc_self ht
  have hw := m.curl t ht'
  have hs := (stress_test dom _ (m.divergence_free dom ht') hw q).2
  have hv := viscous_test _ hw (fun i => m.Dvort i t) (by
    intro i ψ hψ hk' hs'
    rw [hD i ψ hψ hk']
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    rw [interior_zero dom hs' hy,zero_mul,zero_mul]) q
  unfold curlFlux
  rw [← m.value t ht',residual_pair ν _ _ hφ hk χ]
  unfold rotated
  rw [hs,hv,turn_force (F t) q]
  change _ = -deriv χ t * forcePair _ (fun y => turn (gradient (representative Ω q) y)) + _
  rw [curl_force _ hw q]
  ring

/-- Distributional vorticity equation, with the nonlinear transport term and
the actual weak derivatives from the physical Green identity. -/
theorem curl_weak (dom : Domain Ω Γ) (q : TestSpace Ω)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hts : tsupport χ ⊆ Ioo 0 T) :
    IntegrableOn (fun t => deriv χ t * ⟪q.val,m.vort t⟫_ℝ + χ t * m.curlFlux q t) (Ioo 0 T) ∧
    (∫ t in Ioo 0 T, deriv χ t * ⟪q.val,m.vort t⟫_ℝ + χ t * m.curlFlux q t) = 0 := by
  obtain ⟨hφ,hk,hs,hd⟩ := rotated_test q
  have hm := m.momentum _ hφ hk hs hd χ hχ hc hts
  have he := m.curl_residual dom q χ
  exact ⟨hm.2.1.congr he.symm,(integral_congr_ae he).trans hm.2.2⟩


/-- An uncut flux pairing is integrable all the way to zero for an energy-class force. -/
theorem curlFlux_integrable (dom : Domain Ω Γ)
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (q : TestSpace Ω) :
    IntegrableOn (m.curlFlux q) (Icc 0 T) := by
  obtain ⟨hφ,hk,_,_⟩ := rotated_test q
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hF
  have hp := Free.residual_pairable (ν := ν) m.continuous m.energy hF hφ hk
    (contDiff_const (c := (1:ℝ)))
  have he := m.curl_residual dom q (fun _ => 1)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he
  simp only [deriv_const',zero_mul,zero_add,one_mul] at he
  exact hp.2.congr he.symm

/-- Pointwise-in-time vorticity increments of the same motion, including the final time. -/
theorem curl_increment (dom : Domain Ω Γ)
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (q : TestSpace Ω)
    {a : ℝ} (ha : 0 < a) (haT : a < T) {t : ℝ} (ht : t ∈ Icc a T) :
    ⟪q.val,m.vort t - m.vort a⟫_ℝ = ∫ s in a..t, m.curlFlux q s := by
  have hc : ContinuousOn m.vort (Icc a T) :=
    m.curl_continuous.mono fun _ hx => ⟨ha.trans_le hx.1,hx.2⟩
  have hi := (m.curlFlux_integrable dom hF q).mono_set (Icc_subset_Icc_left ha.le)
  rw [inner_sub_right]
  refine time_increment haT (continuousOn_const.inner hc) hi ?_ t ht
  intro χ hχ hk hs
  have hm := (m.curl_weak dom q χ hχ hk (hs.trans (Ioo_subset_Ioo_left ha.le))).2
  have hz (s : ℝ) (hn : s ∉ Ioo a T) :
      deriv χ s * ⟪q.val,m.vort s⟫_ℝ + χ s * m.curlFlux q s = 0 := by
    have hh : s ∉ tsupport χ := fun h => hn (hs h)
    rw [deriv_of_notMem_tsupport hh,image_eq_zero_of_notMem_tsupport hh,zero_mul,zero_mul,add_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hn =>
    hz s (fun h => hn (Ioo_subset_Ioo_left ha.le h))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hm
  exact hm


/-- The initial velocity need not have an L² curl. The initial distributional
curl still gives the exact integration constant in the vorticity equation. -/
theorem curl_from_initial (dom : Domain Ω Γ)
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (q : TestSpace Ω)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ⟪q.val,m.vort t⟫_ℝ + forcePair (m.U 0) (turn ∘ gradient (representative Ω q)) =
      ∫ s in (0:ℝ)..t, m.curlFlux q s := by
  obtain ⟨hφ,hk,_,_⟩ := rotated_test q
  let z (s : ℝ) := -forcePair (m.U s) (rotated q)
  have hz (s : ℝ) (hs : s ∈ Ioc 0 T) : z s = ⟪q.val,m.vort s⟫_ℝ := by
    unfold z rotated
    rw [← m.value s hs]
    exact (congrArg Neg.neg (curl_force _ (m.curl s hs) q)).trans (neg_neg _)
  have hm : MemLp (rotated q) 2 (volume.restrict Ω) :=
    hφ.continuous.memLp_of_hasCompactSupport hk
  have hc : ContinuousOn z (Icc 0 T) := by
    refine (m.continuous.inner (continuousOn_const (c := hm.toLp (rotated q)))).neg.congr ?_
    intro s _
    exact congrArg Neg.neg (Free.velocity_pairing hm (m.U s)).2
  have he : z t - z 0 = ∫ s in (0:ℝ)..t, m.curlFlux q s := by
    refine time_increment (ht.1.trans_le ht.2) hc (m.curlFlux_integrable dom hF q)
      ?_ t (Ioc_subset_Icc_self ht)
    intro χ hχ hk' hs
    refine Eq.trans (integral_congr_ae ?_) (m.curl_weak dom q χ hχ hk' hs).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
    rw [hz s (Ioo_subset_Ioc_self hs')]
  rw [hz t ht] at he
  unfold z at he
  rw [sub_neg_eq_add] at he
  exact he


/-- Comparison identity for two motions with identical data. Neither the
force nor the initial velocity appears in the resulting vorticity balance. -/
theorem curl_difference (dom : Domain Ω Γ) (n : Motion p φ ν T F α)
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (h₀ : m.U 0 = n.U 0)
    (q : TestSpace Ω) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ⟪q.val,m.vort t - n.vort t⟫_ℝ = ∫ s in (0:ℝ)..t,
      ((∫ x in Ω, ⟪testGrad Ω q x,m.vort s x • m.U s x⟫_ℝ) -
        ν * (∑ i : Fin 2, (∫ x in Ω,
          m.Dvort i s x * fderiv ℝ (representative Ω q) x (axis i)))) -
      ((∫ x in Ω, ⟪testGrad Ω q x,n.vort s x • n.U s x⟫_ℝ) -
        ν * (∑ i : Fin 2, (∫ x in Ω,
          n.Dvort i s x * fderiv ℝ (representative Ω q) x (axis i)))) := by
  have hi (r : Motion p φ ν T F α) : IntervalIntegrable (r.curlFlux q) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
      ((r.curlFlux_integrable dom hF q).mono_set (Icc_subset_Icc_right ht.2))
  have he := congrArg₂ (fun a b : ℝ => a - b) (m.curl_from_initial dom hF q ht)
    (n.curl_from_initial dom hF q ht)
  rw [h₀,add_sub_add_right_eq_sub,← intervalIntegral.integral_sub (hi m) (hi n)] at he
  rw [inner_sub_right,he]
  apply intervalIntegral.integral_congr
  intro s _
  exact add_sub_add_right_eq_sub _ _ _

end SingleControl.Wall.Motion
