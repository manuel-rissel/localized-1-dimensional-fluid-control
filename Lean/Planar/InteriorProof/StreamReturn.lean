module

public import Planar.InteriorProof.MovingFlow

/-! # A classical stream criterion for the rotation rule -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
open scoped Real
variable {dom : Domain Ω Γ} {w : X Ω} {f g : Plane → ℝ}
  {P : ℝ → Plane → ℝ} {U : ℝ → X Ω}
local notation "μ" => volume.restrict Ω

theorem lap_plus (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    planarLap (f+g) = planarLap f + planarLap g := by
  rw [Shifts.lap_eq (f+g) (hf.add hg),Moments.lap_add hf hg,
    Shifts.lap_eq f hf, Shifts.lap_eq g hg]

theorem lap_minus (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    planarLap (f-g) = planarLap f - planarLap g := by
  rw [Shifts.lap_eq (f-g) (hf.sub hg),sub_lap hf hg, Shifts.lap_eq f hf,Shifts.lap_eq g hg]

theorem stream_velocity {Q : Data Ω} (dom : Domain Ω Γ)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ω) (hQ : ⇑Q.1 =ᵐ[μ] planarLap f) :
    Velocity dom Q (Extension.field f) := by
  have hw (x : Plane) (hx : x ∈ frontier Ω) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx.2 (dom.isOpen.interior_eq.symm ▸ hs h))
  filter_upwards [laplace_reconstruction dom hf hw hQ] with x hx
  rw [hx]
  simp [vectorEquiv_symm_apply,Extension.field]

theorem stream_advection {Q : Data Ω} (hv : Q ∈ valid dom)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ω) (hQ : ⇑Q.1 =ᵐ[μ] planarLap f) :
    ⇑(selfAdvection Q) =ᵐ[μ] Moments.selfCurl f := by
  obtain ⟨q,rfl⟩ := hv
  have he := stream_velocity dom hf hs hQ
  have hrep : representative Ω q = planarLap f :=
    (representative_represents q).unique ⟨planarLap_smooth hf,
      compact_of_inside dom ((planarLap_support _).trans hs),
      (planarLap_support _).trans hs, hQ.symm⟩
  have h := coupling_ae dom q q.val
  rw [hrep,Shifts.lap_eq _ hf] at h
  refine h.trans ?_
  filter_upwards [he] with x hx
  exact congrArg (fderiv ℝ (Moments.lap f) x) hx

/-- Classical hypotheses for an interior vortex orbit. -/
structure OrbitData (Ω : Set Plane) (P : ℝ → Plane → ℝ) (U : ℝ → X Ω) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry P)
  inside : ∀ t, tsupport (P t) ⊆ Ω
  curl_eq : ∀ t, ⇑(curl Ω (U t)) =ᵐ[volume.restrict Ω] planarLap (P t)
  equation : ∀ t x, HasDerivAt (fun r => planarLap (P r) x) (-Moments.selfCurl (P t) x) t
  separated : ∃ δ : ℝ, 0 < δ ∧ δ < π ∧ ∀ s : ℝ, |s-π| < δ →
    ∀ t, Moments.selfCurl (P (t-s) - P t) = 0

theorem field_smooth_time (hf : ContDiff ℝ ∞ (Function.uncurry P)) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => Extension.field (P t))) := by
  have h := smooth_dx hf
  exact (h.clm_apply contDiff_const).neg.prodMk (h.clm_apply contDiff_const)

theorem field_off {x : Plane} (h : x ∉ tsupport f) : Extension.field f x = 0 := by
  simp [Extension.field, fderiv_of_notMem_tsupport ℝ h]

theorem stream_return (dom : Domain Ω Γ) (hd : OrbitData Ω P U)
    (hU : Function.Periodic U (2*π)) (h₀ : U 0 ∈ Seed.universal w) :
    ∀ t, U t ∈ Seed.universal w := by
  let g := fun t => planarLap (P t)
  have hg := smooth_lap hd.smooth
  have hs : ∀ t, tsupport (g t) ⊆ Ω := fun t => (planarLap_support _).trans (hd.inside t)
  let Y := sample dom hg hs
  have he (t) : ⇑(Y.q t).1 =ᵐ[μ] planarLap (P t) := sample_ae dom hg hs t
  have hv (t) : Y.q t ∈ valid dom := sample_valid dom hg hs t
  have hp (t) := smooth_slice hd.smooth t
  have hy : Unforced dom Y := by
    intro t
    refine ⟨hv t,Lp.ext ?_⟩
    filter_upwards [sample_dt dom hg hs t,
      stream_advection (hv t) (hp t) (hd.inside t) (he t),
      Lp.coeFn_neg (selfAdvection (Y.q t))] with x hw hq hn
    rw [hn,Pi.neg_apply,hq]
    exact hw.trans ((dt_deriv hg t x).unique (hd.equation t x))
  have hc (t) : (Y.q t).1 = curl Ω (U t) := Lp.ext ((he t).trans (hd.curl_eq t).symm)
  have hrich (t) : Rich dom (Y.shift t) (2*π) :=
    compact_rich (field_smooth_time hd.smooth)
      (fun t _ hx => field_off (fun hs => hx (hd.inside t hs)))
      (fun t => stream_velocity dom (hp t) (hd.inside t) (he t)) t _
  refine orbit_return hU hy hc hrich ?_ h₀
  obtain ⟨δ,hδ,hπ,hsep⟩ := hd.separated
  refine ⟨δ,hδ,hπ,fun s h t => ?_⟩
  let Q := Y.q (t-s) - Y.q t
  have hQ : ⇑Q.1 =ᵐ[μ] planarLap (P (t-s) - P t) := by
    rw [lap_minus (hp _) (hp _)]
    exact (Lp.coeFn_sub _ _).trans ((he _).sub (he _))
  have ha := stream_advection (f := P (t-s)-P t) ((valid dom).sub_mem (hv (t-s)) (hv t))
    ((hp _).sub (hp _)) ((tsupport_sub _ _).trans (union_subset (hd.inside _) (hd.inside _))) hQ
  rw [hsep _ h t] at ha
  exact Lp.ext (ha.trans (Lp.coeFn_zero _ _ _).symm)

end Planar.Interior.Passage
