module
public import Boundary.Background

/-!
# The two smooth velocity backgrounds

For a smooth vorticity the weak Dirichlet potential has a smooth ambient
representative. Its rotated gradient is tangent by the weak zero trace.
Uniqueness of the inverse curl identifies this velocity with the one
used in the evolution. The first background is the first harmonic field.
The second includes the velocity induced by the fixed vorticity lift.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}

omit spatialPair in
/-- The value of an ambient smooth field fixes the derivatives of its jet. -/
theorem Domain.background_of_value (dom : Domain Ω Γ)
    {j : H1 Ω} {V : Plane → Vec} (hV : ContDiff ℝ ∞ V)
    (hj : ⇑(j.val 0) =ᵐ[volume.restrict Ω] V) :
    ∃ A : Background Ω, A.j = j ∧ A.V = V := by
  obtain ⟨k,hk,hd⟩ := dom.smooth_jet hV
  refine ⟨⟨k,V,hV,hk,hd⟩,Subtype.ext ?_,rfl⟩
  apply sub_eq_zero.mp
  apply jet_zero dom.isOpen ((H1 Ω).sub_mem k.property j.property)
  rw [PiLp.sub_apply,sub_eq_zero]
  exact Lp.ext (hk.trans hj.symm)

omit spatialPair in
/-- Smooth stream function and its reconstructed velocity. -/
theorem Domain.smooth_stream (dom : Domain Ω Γ)
    {z : Scalar Ω} {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ⇑z =ᵐ[volume.restrict Ω] f) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ (∀ x ∈ frontier Ω, u x = 0) ∧
      (∀ x ∈ Ω, fderiv ℝ (fderiv ℝ u) x (1,0) (1,0) +
        fderiv ℝ (fderiv ℝ u) x (0,1) (0,1) = f x) ∧
      ⇑(val Ω (reconstruction dom.curl_bijective z)) =ᵐ[volume.restrict Ω] turn ∘ gradient u := by
  obtain ⟨B,_,hb⟩ := weak_poisson_compact dom.isOpen dom.bounded
  obtain ⟨ψ,hw⟩ := hb z
  obtain ⟨p,hc,hi,hp⟩ := dom.poisson_family hw hf he
  obtain ⟨u,hu,hu'⟩ := global_of_local dom.isOpen hi (dom.local_smooth_extension p hc)
  have hv : ⇑ψ =ᵐ[volume.restrict Ω] u :=
    hp.trans ((ae_restrict_mem dom.isOpen.measurableSet).mono fun _ hx => hu'.symm hx)
  obtain ⟨hg,hlap⟩ := hw.classical dom.isOpen dom.bounded hu hv hf.continuous he
  obtain ⟨G,hG,_⟩ := dom.smooth_jet (smooth_gradient hu)
  have hB : G.val 0 = B z := Lp.ext (hG.trans hg.symm)
  have ht : turnField Ω (G.val 0) ∈ Solenoidal Ω := by
    rw [hB]
    exact hw.graph.zeroTrace.tangent
  let v : X Ω := ⟨turnJet G.val,turnJet_mem G.property,ht⟩
  have hΔ := laplacian_ae dom.isOpen G z (by rw [hB]; exact hw.test)
  have hcurl : curl Ω v = z := by
    apply Lp.ext
    filter_upwards [curlJet_ae Ω v.val, turnField_ae (G.val 1),
      turnField_ae (G.val 2), hΔ] with x hx h₁ h₂ hω
    refine hx.trans ?_
    change turnField Ω (G.val 1) x 1 - turnField Ω (G.val 2) x 0 = _
    rw [h₁,h₂,turn_one,turn_zero,sub_neg_eq_add,hω]
  refine ⟨u,hu,dom.wall_value hw.graph.zeroTrace hu hv hg,hlap,?_⟩
  rw [← hcurl,reconstruction_curl]
  change ⇑(turnField Ω (G.val 0)) =ᵐ[volume.restrict Ω] _
  filter_upwards [turnField_ae (G.val 0),hG] with x hx h using hx.trans (congrArg turn h)

omit spatialPair in
/-- The curl inverse maps a smooth scalar to an ambient smooth velocity. -/
theorem Domain.smooth_reconstruction (dom : Domain Ω Γ)
    {z : Scalar Ω} {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ⇑z =ᵐ[volume.restrict Ω] f) :
    ∃ V : Plane → Vec, ContDiff ℝ ∞ V ∧
      ⇑(val Ω (reconstruction dom.curl_bijective z)) =ᵐ[volume.restrict Ω] V := by
  obtain ⟨u,hu,_,_,hv⟩ := dom.smooth_stream hf he
  exact ⟨turn ∘ gradient u,turn.contDiff.comp (smooth_gradient hu),hv⟩

theorem TraceLifts.backgrounds (l : TraceLifts w) :
    ∃ A B : Background Ω, A.j = l.velocity.first ∧
      B.j.val = l.velocity.second.val +
        (reconstruction w.mean.dom.curl_bijective l.scalar.value).val := by
  have dom := w.mean.dom
  obtain ⟨A,hA,_⟩ := dom.background_of_value (j := l.velocity.first)
    (vectorEquiv.contDiff.comp (Extension.field_smooth w.first.smooth)) l.first_ae
  obtain ⟨V,hV,hv⟩ := dom.smooth_reconstruction l.scalar.smooth l.scalar.value_ae
  let v := reconstruction dom.curl_bijective l.scalar.value
  let j : H1 Ω := ⟨l.velocity.second.val + v.val,
    (H1 Ω).add_mem l.velocity.second.property v.property.1⟩
  let s := w.first.second w.mean.meanStream
  have h : ⇑(j.val 0) =ᵐ[volume.restrict Ω] (vectorEquiv ∘ Extension.field s.ψ) + V := by
    change ⇑((l.velocity.second.val + v.val) 0) =ᵐ[volume.restrict Ω] _
    rw [PiLp.add_apply]
    exact (Lp.coeFn_add _ _).trans (l.second_ae.add hv)
  obtain ⟨B,hB,_⟩ := dom.background_of_value (j := j)
    ((vectorEquiv.contDiff.comp (Extension.field_smooth s.smooth)).add hV) h
  exact ⟨A,B,hA,congrArg Subtype.val hB⟩

theorem TraceLifts.motion_eq (l : TraceLifts w) {A B : Background Ω}
    (hA : A.j = l.velocity.first)
    (hB : B.j.val = l.velocity.second.val + (reconstruction w.mean.dom.curl_bijective l.scalar.value).val)
    (α β : ℝ → ℝ) (z : ℝ → Scalar Ω) (t : ℝ) :
    (l.motion α β z t).val = α t • A.j.val + β t • B.j.val +
      (reconstruction w.mean.dom.curl_bijective (z t)).val := by
  let K := reconstruction w.mean.dom.curl_bijective
  change α t • l.velocity.first.val + β t • l.velocity.second.val +
    (K (z t + β t • l.scalar.value)).val = _
  rw [map_add, map_smul, hA, hB, smul_add]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, K]
  abel

end LocalizedBoundary
