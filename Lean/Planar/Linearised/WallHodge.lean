module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Contact
public import Boundary.SmoothBackground
public import Boundary.WeakLaplacian
public import FlowAnalysis.GlobalVectorCalculus

/-! # Classical divergence and curl of a reconstructed velocity

The tangent velocity jet has zero trace of its derivative matrix by the
weak solenoidal identity. Uniqueness of weak derivatives identifies that
matrix with the Jacobian of the smooth representative. Continuity removes
the exceptional sets for both physical scalar identities.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff divergence_contDiff)
open scoped ContDiff

variable {Ω Γ : Set Plane}
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 600000

private theorem trace_zero (ho : IsOpen Ω) (v : X Ω) :
    ∀ᵐ z ∂μΩ, v.val 1 z 0 + v.val 2 z 1 = 0 := by
  let j : H1 Ω := ⟨v.val,v.property.1⟩
  have hz := Lp.coeFn_zero ℝ 2 μΩ
  refine Filter.EventuallyEq.trans (f := fun z => v.val 1 z 0 + v.val 2 z 1)
    (laplacian_ae ho j 0 ?_) hz
  intro q hq hk _
  have he : (∫ z in Ω, q z * (0 : Scalar Ω) z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with z h
    rw [h, Pi.zero_apply, mul_zero]
  rw [he, neg_zero]
  exact (val_mem Ω v) q hq hk

private theorem jacobian (dom : Domain Ω Γ) (v : X Ω) (k : Plane → Plane)
    (hk : ContDiff ℝ ∞ k)
    (he : ∀ᵐ z ∂μΩ, val Ω v z = WithLp.toLp 2 ![(k z).1,(k z).2]) (i : Fin 2) :
    ⇑(v.val i.succ) =ᵐ[μΩ] fun z => fderiv ℝ (vectorEquiv ∘ k) z (axis i) := by
  let j : H1 Ω := ⟨v.val,v.property.1⟩
  have hv : ⇑(j.val 0) =ᵐ[μΩ] vectorEquiv ∘ k := by
    filter_upwards [he] with z hz
    refine hz.trans ?_
    ext a
    fin_cases a <;> simp [vectorEquiv,vector]
  obtain ⟨A,hj,hA⟩ := dom.background_of_value (j := j) (vectorEquiv.contDiff.comp hk) hv
  have hd := A.grad i
  rw [hj,hA] at hd
  exact hd

/-- The bounded-domain inverse curl has the prescribed physical curl
and zero divergence at every interior point. -/
theorem hodge (dom : Domain Ω Γ) (w : Scalar Ω) (f : Plane → ℝ) (hf : Continuous f)
    (hw : ⇑w =ᵐ[μΩ] f) (k : Plane → Plane) (hk : ContDiff ℝ ∞ k)
    (he : ∀ᵐ z ∂μΩ, curlVelocity dom w z = WithLp.toLp 2 ![(k z).1,(k z).2]) :
    (∀ x ∈ Ω, FlowAnalysis.PhysicalStress.divergence k x = 0) ∧ EqOn (planarCurl k) f Ω := by
  let v := reconstruction dom.curl_bijective w
  have hc : curlJet Ω v.val = w := curl_reconstruction dom.curl_bijective w
  have hg := jacobian dom v k hk he
  have hid : ∀ᵐ z ∂μΩ, FlowAnalysis.PhysicalStress.divergence k z = 0 ∧
      planarCurl k z = f z := by
    filter_upwards [hg 0,hg 1,trace_zero dom.isOpen v,curlJet_ae Ω v.val,hw]
      with z h₀ h₁ hd hcurl hω
    change v.val 1 z = _ at h₀
    change v.val 2 z = _ at h₁
    rw [hc,hω] at hcurl
    have h := hk.differentiable (by simp) z
    rw [h₀,h₁,fderiv_comp _ (vectorEquiv.differentiable _) h,vectorEquiv.fderiv] at hd hcurl
    unfold FlowAnalysis.PhysicalStress.divergence planarCurl FlowAnalysis.PhysicalStress.directional
    rw [h.hasFDerivAt.fst.fderiv,h.hasFDerivAt.snd.fderiv]
    simpa [vectorEquiv,vector,axis] using And.intro hd hcurl.symm
  have hd : FlowAnalysis.PhysicalStress.divergence k =ᵐ[μΩ] fun _ => 0 :=
    hid.mono fun _ h => h.1
  have hk' : planarCurl k =ᵐ[μΩ] f := hid.mono fun _ h => h.2
  have h := Measure.eqOn_open_of_ae_eq hd dom.isOpen
    (divergence_contDiff hk).continuous.continuousOn continuousOn_const
  exact ⟨fun _ hx => h hx,Measure.eqOn_open_of_ae_eq hk' dom.isOpen
    (planarCurl_contDiff hk).continuous.continuousOn hf.continuousOn⟩

end Planar.Linearised.Wall
