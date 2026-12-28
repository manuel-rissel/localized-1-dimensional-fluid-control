module
public import SingleControl.InvisibleVariation
public import SingleControl.InjectGreen
public import SingleControl.MotionCurl
public import Boundary.CurlViscous

/-! # The harmonic extension and its contribution to the wall forcing -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open scoped ContDiff

theorem test_curl {z : Scalar Ω} {G : H Ω} (hz : DirichletGraph z G)
    {v : H1 Ω} {vort : Scalar Ω} (hv : IsCurl v vort) :
    ⟪G,turnField Ω (v.val 0)⟫_ℝ = ⟪z,vort⟫_ℝ := by
  obtain ⟨q,hq,hd⟩ := hz
  refine tendsto_nhds_unique (hd.inner (𝕜 := ℝ) tendsto_const_nhds)
    ((hq.inner (𝕜 := ℝ) (tendsto_const_nhds (x := vort))).congr (fun n => ?_))
  exact neg_injective ((curl_force v hv (q n)).symm.trans (MotionCurl.turn_force _ (q n)))

theorem test_viscous {z : Scalar Ω} {G : H Ω} (hz : DirichletGraph z G)
    {B : Background Ω} (n : Action B) {vort : Scalar Ω} (hv : IsCurl B.j vort)
    {Y : H Ω} {f : Plane → ℝ} (hg : LiftGraph vort Y f) :
    ⟪G,turnField Ω n.L⟫_ℝ = ⟪G,Y⟫_ℝ := by
  obtain ⟨q,_,hd⟩ := hz
  refine tendsto_nhds_unique (hd.inner (𝕜 := ℝ) tendsto_const_nhds)
    ((hd.inner (𝕜 := ℝ) (tendsto_const_nhds (x := Y))).congr (fun j => ?_))
  obtain ⟨hp,k,hs,_⟩ := representative_represents (q j)
  have h := (n.pair (turn ∘ gradient (representative Ω (q j))) (turn.contDiff.comp (smooth_gradient hp))
    ((compact_gradient k).comp_left (map_zero turn))
    ((tsupport_comp_subset (map_zero turn) _).trans
      ((tsupport_comp_subset (map_zero gradMap) (fderiv ℝ _)).trans
        ((tsupport_fderiv_subset ℝ).trans hs)))).2.2
  exact neg_injective ((curl_viscous B.j hv hg (q j)).symm.trans
    (h.symm.trans (MotionCurl.turn_force _ (q j))))

theorem harmonic_gradient (dom : Domain Ω Γ) {u : Switched.Stream} (hu : u.Harmonic Ω)
    {U : H Ω} (hU : ⇑U =ᵐ[volume.restrict Ω] gradient u.ψ)
    {z : Scalar Ω} {G : H Ω} (hz : DirichletGraph z G) : ⟪G,U⟫_ℝ = 0 := by
  obtain ⟨j,hj,he⟩ := u.jet dom hu
  have h := test_curl hz ((isCurl_iff j _).mpr hj)
  have ht : turnField Ω (j.val 0) = -U := by
    apply Lp.ext
    filter_upwards [he,hU,turnField_ae (j.val 0),Lp.coeFn_neg U] with y hy hy' ht hn
    rw [ht,hy,hn,Pi.neg_apply,hy']
    ext i
    fin_cases i <;> simp [vector,Extension.field]
  simpa [ht] using h

theorem mode_gradient (m : DirichletModes Ω) (i : m.ι) {z : Scalar Ω} {G : H Ω}
    (hz : DirichletGraph z G) : ⟪m.G i,G⟫_ℝ = m.l i * ⟪m.e i,z⟫_ℝ := by
  rw [real_inner_comm G (m.G i),hz.energy_test (m.weak i),real_inner_smul_right,
    real_inner_comm,neg_mul,neg_neg]

theorem test_harmonic_difference (dom : Domain Ω Γ)
    {u : Switched.Stream} (hu : u.Harmonic Ω) {X : Scalar Ω}
    (hX : ⇑X =ᵐ[volume.restrict Ω] u.ψ) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : EqOn u.ψ f (frontier Ω)) {Z : Scalar Ω} (hZ : ⇑Z =ᵐ[volume.restrict Ω] f)
    {Y : H Ω} (hY : ⇑Y =ᵐ[volume.restrict Ω] Spatial.gradient f)
    (m : DirichletModes Ω) (i : m.ι) :
    ⟪m.G i,Y⟫_ℝ = m.l i * ⟪m.e i,Z-X⟫_ℝ := by
  have h := Injection.continuous_mem dom (continuous_gradient u.smooth)
  let U := h.toLp (Spatial.gradient u.ψ)
  have hU : ⇑U =ᵐ[volume.restrict Ω] Spatial.gradient u.ψ := h.coeFn_toLp
  have hg : DirichletGraph (Z-X) (Y-U) := by
    refine Injection.smooth_graph dom (hf.sub u.smooth) (fun y hy => sub_eq_zero.mpr (he hy).symm)
      ((Lp.coeFn_sub Z X).trans (hZ.sub hX)) ?_
    filter_upwards [Lp.coeFn_sub Y U,hY,hU] with y h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
    ext i
    fin_cases i <;> simp [fderiv_fun_sub (hf.differentiable (by simp) y)
      (u.smooth.differentiable (by simp) y)]
  rw [← mode_gradient m i hg,inner_sub_right,harmonic_gradient dom hu hU (m.weak i).graph,sub_zero]

variable [pa : GatePair] {d : Chart Ω Γ} {w : HarmonicLifts d}
  {B : Background Ω}

theorem lift_coefficients (l : TraceLifts w)
    (hB : B.j.val = l.velocity.second.val +
      (reconstruction w.mean.dom.curl_bijective l.scalar.value).val)
    (n : Action B) {u : Switched.Stream} (hu : u.Harmonic Ω)
    {X : Scalar Ω} (hX : ⇑X =ᵐ[volume.restrict Ω] u.ψ)
    (he : EqOn u.ψ l.scalar.ζ (frontier Ω)) (m : DirichletModes Ω) (i : m.ι) :
    ⟪m.G i,turnField Ω (B.j.val 0)⟫_ℝ = ⟪m.e i,l.scalar.value⟫_ℝ ∧
    ⟪m.G i,turnField Ω n.L⟫_ℝ = m.l i * ⟪m.e i,l.scalar.value-X⟫_ℝ := by
  have hv : IsCurl B.j l.scalar.value := by
    rw [isCurl_iff,hB,map_add,l.velocity.curl_second,zero_add]
    exact curl_reconstruction _ _
  have h := Injection.continuous_mem w.mean.dom (continuous_gradient l.scalar.smooth)
  let Y := h.toLp _
  have hY : ⇑Y =ᵐ[volume.restrict Ω] Spatial.gradient l.scalar.ζ := h.coeFn_toLp
  have hg : LiftGraph l.scalar.value Y l.scalar.ζ := by
    refine ⟨l.scalar.smooth,0,0,⟨fun _ => 0,tendsto_const_nhds,by simp⟩,?_,?_⟩
    · filter_upwards [l.scalar.value_ae,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with y hy he
      rw [hy,he,Pi.zero_apply,zero_add]
    · filter_upwards [hY,Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with y hy he
      rw [hy,he,Pi.zero_apply,zero_add]
  exact ⟨test_curl (m.weak i).graph hv,(test_viscous (m.weak i).graph n hv hg).trans
    (test_harmonic_difference w.mean.dom hu hX l.scalar.smooth he l.scalar.value_ae hY m i)⟩

end SingleControl.Invisible
