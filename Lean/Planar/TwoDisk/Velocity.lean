module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Fields
public import Planar.WallEvolution.Interaction

/-! # Velocity jets for smooth inputs in a bounded domain -/

@[expose] public noncomputable section
namespace Planar.Interior.TwoDisk
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts Moments Metric
open FlowAnalysis.PhysicalStress (divergence clm_apply_coordinates)
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
variable {u v : Plane → Plane} {f g : Plane → ℝ} {c p z : Plane} {r b ρ R L : ℝ}
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)
open FlowAnalysis.GlobalVectorCalculus (planarCurl_contDiff planarCurl_tsupport_subset)
variable {O B : Set Plane} {a t s : ℝ}
open Passage WallEvolution
variable {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)} {V W : Data Ω}
local notation "μ" => volume.restrict Ω

theorem derivatives (hu : ContDiff ℝ ∞ u) (x : Plane) :
    (∀ d, fderiv ℝ (vectorEquiv ∘ u) x d 0 = fderiv ℝ (fun q => (u q).1) x d) ∧
    (∀ d, fderiv ℝ (vectorEquiv ∘ u) x d 1 = fderiv ℝ (fun q => (u q).2) x d) := by
  have h := hu.differentiable (by simp) x
  have h₁ := h.hasFDerivAt.fst.fderiv
  have h₂ := h.hasFDerivAt.snd.fderiv
  rw [fderiv_comp _ (vectorEquiv.differentiable _) h,vectorEquiv.fderiv]
  constructor
  · intro d
    rw [h₁]
    simp [vectorEquiv,vector]
  · intro d
    rw [h₂]
    simp [vectorEquiv,vector]

/-- The jet represents the given vector field and has its classical curl. -/
theorem Supported.jet (h : Supported Ω u) (dom : Domain Ω Γ) :
    ∃ v : X Ω, ⇑(val Ω v) =ᵐ[μ] vectorEquiv ∘ u ∧ ⇑(curl Ω v) =ᵐ[μ] planarCurl u := by
  have hs : tsupport (vectorEquiv ∘ u) ⊆ tsupport u := by
    apply closure_mono
    exact fun x hx h => hx (by rw [Function.comp_apply,h,map_zero])
  have hd (x : Plane) : Spatial.divergence (vectorEquiv ∘ u) x = 0 := by
    rw [Spatial.divergence,Fin.sum_univ_two,(derivatives h.smooth x).1,(derivatives h.smooth x).2]
    exact h.sol x
  obtain ⟨v,hv,he⟩ := test_jet dom.isOpen (vectorEquiv.contDiff.comp h.smooth)
    (h.compact.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans h.inside) hd
  refine ⟨v,hv,?_⟩
  filter_upwards [curlJet_ae Ω v.val,he 0,he 1] with x hx h₀ h₁
  refine hx.trans ?_
  change v.val (0:Fin 2).succ x 1 - v.val (1:Fin 2).succ x 0 = _
  rw [h₀,h₁,(derivatives h.smooth x).2,(derivatives h.smooth x).1]
  rfl

theorem Supported.realize (h : Supported Ω u) (dom : Domain Ω Γ) :
    ∃ V ∈ valid dom, Velocity dom V u ∧ ⇑V.1 =ᵐ[μ] planarCurl u := by
  obtain ⟨v,hv,he⟩ := h.jet dom
  have hs := (planarCurl_tsupport_subset u).trans h.inside
  let q : TestSpace Ω := ⟨curl Ω v,planarCurl u,planarCurl_contDiff h.smooth,
    compact_of_inside dom hs,hs,he.symm⟩
  refine ⟨pack dom q,pack_valid dom q,?_,he⟩
  change (fun x => vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective (curl Ω v)) x)) =ᵐ[μ] u
  rw [reconstruction_curl]
  filter_upwards [hv] with x hx
  rw [hx,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem Supported.realize_unique (h : Supported Ω u) (hV : ⇑V.1 =ᵐ[μ] planarCurl u)
    (dom : Domain Ω Γ) : Velocity dom V u := by
  obtain ⟨W,_,hv,he⟩ := h.realize dom
  unfold Velocity
  rw [show V.1 = W.1 from Lp.ext (hV.trans he.symm)]
  exact hv

/-- Pull back a closed velocity space to its field representatives.
No regularity of a representative is needed for the linear operations. -/
def wall (E : Submodule ℝ (X Ω)) : Submodule ℝ (Plane → Plane) where
  carrier := {u | ∃ v ∈ E, ⇑(val Ω v) =ᵐ[μ] vectorEquiv ∘ u}
  zero_mem' := by
    refine ⟨0,E.zero_mem,?_⟩
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx
    exact hx.trans (by simp)
  add_mem' := by
    rintro u w ⟨v,hv,he⟩ ⟨z,hz,hf⟩
    refine ⟨v+z,E.add_mem hv hz,?_⟩
    rw [map_add]
    filter_upwards [Lp.coeFn_add (val Ω v) (val Ω z),he,hf] with x hx he' hf'
    simp only [hx,he',hf',Pi.add_apply,Function.comp_apply,map_add]
  smul_mem' := by
    rintro a u ⟨v,hv,he⟩
    refine ⟨a • v,E.smul_mem _ hv,?_⟩
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul a (val Ω v),he] with x hx he'
    simp only [hx,he',Pi.smul_apply,Function.comp_apply,map_smul]

theorem wall_iff (h : Velocity dom V u) : u ∈ wall E ↔ state dom V ∈ E := by
  have he : ⇑(val Ω (state dom V)) =ᵐ[μ] vectorEquiv ∘ u := by
    filter_upwards [h] with x hx
    rw [Function.comp_apply,← hx,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  refine ⟨?_,fun h' => ⟨_,h',he⟩⟩
  rintro ⟨v,hv,hv'⟩
  rwa [show state dom V = v from val_injective dom.isOpen (Lp.ext (he.trans hv'.symm))]

theorem wall_interacts (hi : Interacts dom E) (hu : Supported Ω u) (hv : Supported Ω v)
    (hs : Steady u) (hum : u ∈ wall E) (hvm : v ∈ wall E) : hasCurl E (mixed u v) := by
  obtain ⟨V,hV,h₁,h₂⟩ := hu.realize dom
  obtain ⟨W,hW,h₃,h₄⟩ := hv.realize dom
  have hu' {T : Data Ω} {w : Plane → Plane} (hw : Velocity dom T w) := advection_ae hV (planarCurl_contDiff hu.smooth)
    ((planarCurl_tsupport_subset _).trans hu.inside) h₂ hw
  have hv' := advection_ae hW (planarCurl_contDiff hv.smooth)
    ((planarCurl_tsupport_subset _).trans hv.inside) h₄ h₁
  have hself : selfAdvection V = 0 := by
    apply Lp.ext
    exact (hu' h₁).trans ((EventuallyEq.of_eq hs).trans (Lp.coeFn_zero ..).symm)
  have hb : convection dom V ∈ E := by rw [convection,hself,map_zero]; exact E.zero_mem
  refine ⟨_,hi V hV ((wall_iff h₁).mp hum) hb W hW ((wall_iff h₃).mp hvm),?_⟩
  rw [interaction,curl_reconstruction,linearized,add_comm]
  exact (Lp.coeFn_add ..).trans (hv'.add (hu' h₃))

end Planar.Interior.TwoDisk
