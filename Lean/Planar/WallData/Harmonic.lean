module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallData.Normal

/-! # The weak normal trace and the classical Neumann problem -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open Planar.ArcControl
variable {x : Plane} {f g q : Plane → ℝ}

/-- A solenoidal H¹ field with the prescribed normal trace. A smooth
lifting of the normal trace is subtracted, and the remainder pairs to
zero against every gradient. -/
def Prescribed (dom : Domain Ω Γ) (q : Plane → ℝ) (u : H1 Ω) : Prop :=
  ∃ (ψ : Plane → ℝ) (h : ContDiff ℝ ∞ ψ), EqOn (normal dom ψ) q (frontier Ω) ∧
    u.val 0 - (jet dom h).val 0 ∈ Solenoidal Ω

theorem Prescribed.difference {u v : H1 Ω}
    (hu : Prescribed dom q u) (hv : Prescribed dom q v) :
    u.val 0 - v.val 0 ∈ Solenoidal Ω := by
  obtain ⟨f,hf,he,hu⟩ := hu
  obtain ⟨g,hg,hk,hv⟩ := hv
  have ht := same_normal dom hf hg (he.trans hk.symm)
  simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right] using
    (Solenoidal Ω).sub_mem ((Solenoidal Ω).add_mem hu ht) hv

theorem prescribed_potential (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ)
    (he : EqOn (normal dom ψ) q (frontier Ω)) :
    Prescribed dom q (potential dom h) := by
  refine ⟨ψ,h,he,?_⟩
  let z := read dom (lap_smooth h).continuous
  change (jet dom h).val 0 - val Ω (reconstruction dom.curl_bijective z) -
    (jet dom h).val 0 ∈ Solenoidal Ω
  rw [sub_right_comm,sub_self,zero_sub]
  exact (Solenoidal Ω).neg_mem (val_mem Ω _)

theorem prescribed_add {u : H1 Ω} (hu : Prescribed dom q u) (z : Scalar Ω) :
    Prescribed dom q (u + dom.tangent z) := by
  obtain ⟨f,hf,he,h⟩ := hu
  refine ⟨f,hf,he,?_⟩
  change u.val 0 + val Ω (reconstruction dom.curl_bijective z) - (jet dom hf).val 0 ∈ Solenoidal Ω
  rw [add_sub_right_comm]
  exact (Solenoidal Ω).add_mem h (val_mem Ω _)

theorem reconstruct {u v : H1 Ω} (hu : Prescribed dom q u)
    (hv : Prescribed dom q v) (h₀ : curlJet Ω v.val = 0) :
    u = v + dom.tangent (curlJet Ω u.val) := by
  let w : X Ω := ⟨(u-v).val,(u-v).property,hu.difference hv⟩
  have he : curl Ω w = curlJet Ω u.val := by
    change curlJet Ω (u.val - v.val) = _
    rw [map_sub,h₀,sub_zero]
  rw [← he,Domain.tangent,reconstruction_curl]
  change u = v + (u-v)
  abel

/-- Classical normalized Neumann problem (3.1) and its velocity jet. -/
structure IsPotential (dom : Domain Ω Γ) (q : Plane → ℝ) (v : H1 Ω) : Prop where
  prescribed : Prescribed dom q v
  irrotational : curlJet Ω v.val = 0
  primitive : ∃ H : Plane → ℝ, ContDiff ℝ 1 H ∧ ContDiffOn ℝ ∞ H Ω ∧
    (∫ x in Ω, H x) = 0 ∧ (∀ x ∈ Ω, planarLap H x = 0) ∧
    (∀ x ∈ frontier Ω, ⟪WallDepth.wallNormal dom x,gradient H x⟫_ℝ = q x) ∧
    ⇑(v.val 0) =ᵐ[μΩ] gradient H

theorem harmonic_gradient (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ) {p : Plane → ℝ}
    (hp : ContDiff ℝ 1 p) (he : EqOn (gradient p) (stream ψ) (closure Ω)) :
    ContDiffOn ℝ ∞ p Ω ∧ ∀ x ∈ Ω, planarLap p x = 0 := by
  have hD : EqOn (fderiv ℝ p) (form ψ) Ω := by
    intro x hx
    have hi := (he (subset_closure hx)).trans (form_gradient ψ x).symm
    change gradMap (fderiv ℝ p x) = _ at hi
    apply ContinuousLinearMap.ext
    intro v
    have h₀ := congrArg (fun y : Vec => y 0) hi
    have h₁ := congrArg (fun y : Vec => y 1) hi
    simp only [gradMap_zero,gradMap_one] at h₀ h₁
    rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ p x),
      FlowAnalysis.PhysicalStress.clm_apply_coordinates (form ψ x),h₀,h₁]
  have hc : ContDiffOn ℝ ∞ p Ω := by
    have h₁ : ContDiff ℝ ∞ (form ψ) := rotation.contDiff.comp (h.fderiv_right (by simp))
    have h₂ : ContDiffOn ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)+1) p Ω := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen dom.isOpen]
      exact ⟨(hp.differentiable one_ne_zero).differentiableOn,by simp,h₁.contDiffOn.congr hD⟩
    simpa using h₂
  refine ⟨hc,fun x hx => ?_⟩
  have hd := ((hc.contDiffAt (dom.isOpen.mem_nhds hx)).fderiv_right
    (m := 1) (by simp)).differentiableAt one_ne_zero
  have h₂ : fderiv ℝ (gradient p) x = gradMap.comp (fderiv ℝ (fderiv ℝ p) x) :=
    (gradMap.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have he' : gradient p =ᶠ[𝓝 x] stream ψ :=
    (dom.isOpen.eventually_mem hx).mono fun _ ha => he (subset_closure ha)
  have hh : divergence (stream ψ) x = 0 := divergence_turn_gradient h x
  rw [divergence,← he'.fderiv_eq,h₂,Fin.sum_univ_two] at hh
  simpa [axis,planarLap] using hh

theorem isPotential (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ)
    (he : EqOn (normal dom ψ) q (frontier Ω)) :
    IsPotential dom q (potential dom h) := by
  obtain ⟨u,hu,huψ,hl,hv⟩ := harmonic_stream dom h
  obtain ⟨p,hp,h₀,hg⟩ := gradient_potential dom hu hl
  obtain ⟨hs,hd⟩ := harmonic_gradient dom hu hp (fun _ hx => hg _ hx)
  refine ⟨prescribed_potential dom h he,potential_curl dom h,p,hp,hs,h₀,hd,?_,?_⟩
  · intro x hx
    rw [hg x hx.1]
    exact ((normal_eq dom hu h huψ) hx).trans (he hx)
  · exact hv.trans ((ae_restrict_mem dom.isOpen.measurableSet).mono fun _ hx =>
      (hg _ (subset_closure hx)).symm)

end Planar.WallData
