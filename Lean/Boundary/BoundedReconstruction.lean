module
public import Boundary.GraphLoad
public import Boundary.SmoothBackground

/-!
# Bounded velocity for Dirichlet vorticity

A first-order scalar load gives a stream with three derivatives in
square mean. Each first derivative has a continuous representative
on the closed fluid domain. The uniqueness of weak derivatives
identifies these representatives with the velocity after rotation.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open MeasureTheory Set Filter Spatial SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev

variable {Ω Γ : Set Plane} {z ψ : Scalar Ω} {G D : H Ω}

private theorem h3_potential (h : Domain Ω Γ) (hg : DirichletGraph z G)
    (hw : WeakPoisson z ψ D) :
    ∃ U : W^{3,2}(region Ω),
      baseRepresentative U =ᵐ[volume.restrict (region Ω)] ψ ∘ vectorEquiv.symm := by
  obtain ⟨Z,hZ⟩ := hg.load h.isOpen
  obtain ⟨u,hu⟩ := atlas_solution (region_open h.isOpen) (region_bounded h.bounded)
    (euclidLoad h.isOpen z)
  obtain ⟨U,hU⟩ := poisson_orders_of_Hk h.isOpen h.bounded h.smooth_graph Z _ hZ u hu
  refine ⟨U,hU.trans ?_⟩
  have he := atlas_value h.isOpen hw hu
  filter_upwards [(inverse_volume h.isOpen).quasiMeasurePreserving.ae_eq_comp he] with x hx
  simp only [Function.comp_apply,vectorEquiv.apply_symm_apply] at hx
  exact hx.symm

private theorem continuous_gradient_of_load (h : Domain Ω Γ) (hg : DirichletGraph z G)
    (hw : WeakPoisson z ψ D) :
    ∃ P : Plane → Vec, Continuous P ∧ ⇑D =ᵐ[volume.restrict Ω] P := by
  obtain ⟨U,hU⟩ := h3_potential h hg hw
  have hp (i : Fin 2) : ∃ p : Vec → ℝ, Continuous p ∧
      (fun x => D (vectorEquiv.symm x) i) =ᵐ[volume.restrict (region Ω)] p := by
    let V : W^{2,2}(region Ω) := derivativeWordCLM (r := 2) [i] (by simp) U
    obtain ⟨p,hp,he⟩ := h2_continuous h.isOpen h.bounded (h.smooth_graph 2) V
    refine ⟨p,hp,EventuallyEq.trans ?_ he⟩
    apply (hw.graph.weak_gradient h.isOpen i).unique_ae (region_open h.isOpen)
    unfold V
    rw [baseRepresentative_derivativeWordCLM]
    exact (U.property.hasWeakDerivativeOn_list [i] (by simp)).congr_ae hU .rfl
  choose p hc he using hp
  let P : Plane → Vec := fun x => vectorEquiv (p 0 (vectorEquiv x),p 1 (vectorEquiv x))
  refine ⟨P,vectorEquiv.continuous.comp
    (((hc 0).prodMk (hc 1)).comp vectorEquiv.continuous),?_⟩
  have ha (i : Fin 2) := (coord_volume h.isOpen).quasiMeasurePreserving.ae_eq_comp (he i)
  filter_upwards [ha 0,ha 1] with x h₀ h₁
  simp only [Function.comp_apply,vectorEquiv.symm_apply_apply] at h₀ h₁
  apply vectorEquiv.symm.injective
  unfold P
  rw [vectorEquiv.symm_apply_apply]
  exact Prod.ext h₀ h₁

theorem Domain.continuous_reconstruction (h : Domain Ω Γ) (hg : DirichletGraph z G) :
    ∃ V : Plane → Vec, Continuous V ∧
      ⇑(val Ω (reconstruction h.curl_bijective z)) =ᵐ[volume.restrict Ω] V := by
  obtain ⟨B,_,hb⟩ := weak_poisson_compact h.isOpen h.bounded
  obtain ⟨ψ,hw⟩ := hb z
  obtain ⟨P,hP,hD⟩ := continuous_gradient_of_load h hg hw
  obtain ⟨Q,hQ⟩ := h2_of_smooth h.isOpen h.bounded h.smooth _ _ _ hw
  have ht : turnField Ω (Q.val 0) ∈ Solenoidal Ω := by
    rw [hQ]
    exact hw.graph.zeroTrace.tangent
  let v : X Ω := ⟨turnJet Q.val, turnJet_mem Q.property,ht⟩
  have hΔ := laplacian_ae h.isOpen Q z (by rw [hQ]; exact hw.test)
  have hcurl : curl Ω v = z := by
    apply Lp.ext
    filter_upwards [curlJet_ae Ω v.val,turnField_ae (Q.val 1),turnField_ae (Q.val 2),hΔ]
      with x hx h₁ h₂ hω
    refine hx.trans ?_
    change turnField Ω (Q.val 1) x 1 - turnField Ω (Q.val 2) x 0 = _
    rw [h₁,h₂,turn_one,turn_zero,sub_neg_eq_add,hω]
  refine ⟨turn ∘ P,turn.continuous.comp hP,?_⟩
  rw [← hcurl,reconstruction_curl]
  change ⇑(turnField Ω (Q.val 0)) =ᵐ[volume.restrict Ω] _
  rw [hQ]
  filter_upwards [turnField_ae (B z),hD] with x hx hx' using hx.trans (congrArg turn hx')

theorem Domain.bounded_reconstruction (h : Domain Ω Γ) (hg : DirichletGraph z G) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict Ω, ‖val Ω (reconstruction h.curl_bijective z) x‖ ≤ C := by
  obtain ⟨V,hV,he⟩ := h.continuous_reconstruction hg
  obtain ⟨C,hC⟩ := h.bounded.isCompact_closure.exists_bound_of_continuousOn hV.continuousOn
  refine ⟨C,?_⟩
  filter_upwards [he,ae_restrict_mem h.isOpen.measurableSet] with x hx hx'
  rw [hx]
  exact hC x (subset_closure hx')

end LocalizedBoundary
