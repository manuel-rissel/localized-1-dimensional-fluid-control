module

public import Planar.WallEvolution.Periodic

/-! # The constant Euler path for arbitrary smooth vorticity -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

local notation "μ" => volume.restrict Ω

/-- Each admitted vorticity has a smooth representative of the
associated tangent velocity. -/
theorem smooth_velocity (hv : V ∈ valid dom) :
    ∃ u : Plane → Plane, ContDiff ℝ ∞ u ∧ Velocity dom V u := by
  obtain ⟨q,rfl⟩ := hv
  have hq := representative_represents q
  obtain ⟨p,hp,_,_,he⟩ := dom.smooth_stream hq.1 hq.2.2.2.symm
  refine ⟨vectorEquiv.symm ∘ turn ∘ gradient p,
    vectorEquiv.symm.contDiff.comp (turn.contDiff.comp (smooth_gradient hp)),?_⟩
  filter_upwards [he] with x hx
  exact congrArg vectorEquiv.symm hx

theorem valid_scalar (hv : V ∈ valid dom) :
    ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Ω ∧ ⇑V.1 =ᵐ[μ] f := by
  obtain ⟨q,rfl⟩ := hv
  have h := representative_represents q
  exact ⟨_,h.1,h.2.1,h.2.2.1,h.2.2.2.symm⟩

theorem advection_ae (hw : W ∈ valid dom) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ω) (he : ⇑W.1 =ᵐ[μ] f)
    {u : Plane → Plane} (hu : Velocity dom V u) :
    ⇑(W.2.2.1 V.1) =ᵐ[μ] fun x => fderiv ℝ f x (u x) := by
  obtain ⟨q,rfl⟩ := hw
  have h := coupling_ae dom q V.1
  have hr : representative Ω q = f := (representative_represents q).unique
    ⟨hf,compact_of_inside dom hs,hs,he.symm⟩
  rw [hr] at h
  refine h.trans ?_
  filter_upwards [hu] with x hx
  exact congrArg (fderiv ℝ f x) hx

theorem valid_advection (hv : V ∈ valid dom) (hw : W ∈ valid dom) :
    ∃ D ∈ valid dom, D.1 = W.2.2.1 V.1 := by
  obtain ⟨u,hu,hvel⟩ := smooth_velocity hv
  obtain ⟨f,hf,_,hs,he⟩ := valid_scalar hw
  let g (x : Plane) := fderiv ℝ f x (u x)
  have hg : ContDiff ℝ ∞ g := (hf.fderiv_right (by simp)).clm_apply hu
  have hi : tsupport g ⊆ Ω := by
    refine Subset.trans (closure_minimal ?_ (isClosed_tsupport f)) hs
    intro x hx
    by_contra h
    exact hx (show g x = 0 by dsimp only [g]; rw [fderiv_of_notMem_tsupport ℝ h]; rfl)
  exact ⟨_,pack_valid dom (test dom hg hi),Lp.ext ((value_ae dom hg.continuous).trans
    (advection_ae hw hf hs he hvel).symm)⟩

theorem valid_linearized (hv : V ∈ valid dom) (hw : W ∈ valid dom) :
    ∃ D ∈ valid dom, D.1 = linearized V W := by
  obtain ⟨A,ha,ha'⟩ := valid_advection hw hv
  obtain ⟨B,hb,hb'⟩ := valid_advection hv hw
  exact ⟨A+B,(valid dom).add_mem ha hb,by rw [Prod.fst_add,ha',hb']; rfl⟩

def fixed (V : Data Ω) : Motion Ω where
  q _ := V
  r _ := 0
  cont := continuous_const
  slope := continuous_const
  deriv t := hasDerivAt_const t _

theorem stationary (hv : V ∈ valid dom) (hd : D ∈ valid dom)
    (he : D.1 = selfAdvection V) (S : ℝ) : Driven dom (fixed V) D S := by
  obtain ⟨u,hu,hv'⟩ := smooth_velocity hv
  obtain ⟨f,hf,hc,hs,hf'⟩ := valid_scalar hv
  refine ⟨hd,fun t _ => ⟨hv,?_⟩,⟨fun _ => u,hu.comp contDiff_snd,fun _ _ => hv'⟩,
    ⟨fun _ => f,hf.comp contDiff_snd,tsupport f,hc,hs,fun _ _ => ⟨Subset.rfl,hf'⟩⟩⟩
  change (0 : Scalar Ω) = D.1 - selfAdvection V
  rw [he,sub_self]

/-- Projected self-advection and the mixed interaction, in the velocity space. -/
def convection (dom : Domain Ω Γ) (V : Data Ω) : X Ω :=
  reconstruction dom.curl_bijective (selfAdvection V)

def interaction (dom : Domain Ω Γ) (V W : Data Ω) : X Ω :=
  reconstruction dom.curl_bijective (linearized V W)

theorem fixed_preserves (h : Returns.Stable (rule dom) E)
    (hv : V ∈ valid dom) (he : state dom V ∈ E) (hb : convection dom V ∈ E) (hS : 0 < S) :
    Preserves dom (fixed V) S E := by
  obtain ⟨D,hd,hd'⟩ := valid_advection hv hv
  exact preserves (stationary hv hd hd' S) hS h he he
    (by rw [state,hd']; exact hb)

theorem reverse_response (h : Response dom (fixed V) 0 S v z) :
    Response dom (fixed (-V)) 0 S z v := by
  intro ε hε
  obtain ⟨P,hp,h₀,h₁⟩ := h ε hε
  refine ⟨turnTime P S,?_,?_,?_⟩
  · intro t ht
    have ht' : S-t ∈ Icc 0 S := ⟨sub_nonneg.mpr ht.2,sub_le_self S ht.1⟩
    have hh := hp (S-t) ht'
    refine ⟨hh.1,?_⟩
    have hm (W : Data Ω) (f : Scalar Ω) :
        defect 0 (-V) W (-f) = -defect 0 V W f := by
      simp only [defect_zero,linearized,Prod.fst_neg,Prod.snd_neg,map_neg,neg_apply]
      abel
    simp only [fixed,turnTime,hm,norm_neg]
    exact hh.2
  · simpa only [turnTime,sub_zero] using h₁
  · simpa only [turnTime,sub_self] using h₀

theorem fixed_exists (hv : V ∈ valid dom) (hS : 0 ≤ S) (v : X Ω) :
    ∃ z, Response dom (fixed V) 0 S v z := by
  obtain ⟨D,hd,hd'⟩ := valid_advection hv hv
  exact exists_response (stationary hv hd hd' S).rich (left_mem_Icc.mpr hS) v

/-- Both directions of stationary invariance, using the negative
background for negative elapsed time. -/
theorem fixed_onto (h : Returns.Stable (rule dom) E)
    (hv : V ∈ valid dom) (he : state dom V ∈ E) (hb : convection dom V ∈ E) (hS : 0 < S)
    (z : X Ω) : z ∈ E ↔ ∃ v ∈ E, Response dom (fixed V) 0 S v z := by
  constructor
  · intro hz
    have hv' := (valid dom).neg_mem hv
    have he' : state dom (-V) ∈ E := by
      rw [state,Prod.fst_neg,map_neg]
      exact E.neg_mem he
    have hb' : convection dom (-V) ∈ E := by
      unfold convection selfAdvection at *
      rw [Prod.fst_neg,Prod.snd_neg,Prod.snd_neg,Prod.fst_neg,neg_apply,map_neg V.2.2.1,neg_neg]
      exact hb
    obtain ⟨v,hv''⟩ := fixed_exists hv' hS.le z
    refine ⟨v,fixed_preserves h hv' he' hb' hS _ (left_mem_Icc.mpr hS.le) _ hz _ hv'',?_⟩
    simpa only [neg_neg] using reverse_response hv''
  · rintro ⟨v,hv',hr⟩
    exact fixed_preserves h hv he hb hS _ (left_mem_Icc.mpr hS.le) _ hv' _ hr

end Planar.Interior.WallEvolution
