module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Data

/-! # The periodic Euler orbit in the rotation rule -/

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

open Passage
open scoped ComplexConjugate Real
variable {q d α β y w : ℂ} {x : Plane}
local notation "τ" => Planar.Rotations.turn
open WallEvolution
variable {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)} {V W : Data Ω}
local notation "μ" => volume.restrict Ω

variable {D : Data Ω}

variable {Z : Motion Ω}

/-- Vorticity data for the moving part of a rotation. -/
structure TurnsWith (dom : Domain Ω Γ) (q : ℂ) (v : Plane → Plane) (Z : Motion Ω) : Prop where
  validAt : ∀ t, Z.q t ∈ valid dom
  curl : ∀ t, ⇑(Z.q t).1 =ᵐ[μ] turningCurl q v t
  slope : ∀ t, ⇑(Z.r t) =ᵐ[μ] dt (turningCurl q v) t

theorem turns_exist (dom : Domain Ω Γ) (hv : Supported (disk (χ q) r) v)
    (hr : 0 < r) (hz : disk (χ q) r ⊆ Ω) :
    ∃ Z, TurnsWith dom q v Z := by
  have hg := turningCurl_smooth hv.smooth q
  have hs : ∀ t, tsupport (turningCurl q v t) ⊆ Ω :=
    fun t => (planarCurl_tsupport_subset _).trans ((hv.turn hr (phase_norm t)).inside.trans hz)
  exact ⟨sample dom hg hs,sample_valid dom hg hs,sample_ae dom hg hs,sample_dt dom hg hs⟩

theorem TurnsWith.velocity (h : TurnsWith dom q v Z)
    (hv : Supported (disk (χ q) r) v) (hr : 0 < r) (hz : disk (χ q) r ⊆ Ω)
    (hu : Velocity dom V u) (t : ℝ) :
    Velocity dom ((plus V Z).q t) (u + rotate q (phase t) v) :=
  velocity_add hu (((hv.turn hr (phase_norm t)).mono hz).realize_unique (h.curl t) dom)

theorem TurnsWith.entire (h : TurnsWith dom q v Z)
    (hv : Supported (disk (χ q) r) v) (hr : 0 < r) (hz : disk (χ q) r ⊆ Ω)
    (hs : Steady v) (hV : V ∈ valid dom) (hu : Velocity dom V u) (hu' : ContDiff ℝ ∞ u)
    (hcore : Core u q r 1) (hD : D.1 = selfAdvection V) :
    Entire dom (plus V Z) D := by
  intro t
  have hw := (hv.turn hr (phase_norm t)).mono hz
  have hw' := hw.realize_unique (h.curl t) dom
  have hb := supported_self (h.validAt t) hw (h.curl t) (hs.rotate hv.smooth (phase_norm t) q)
  obtain ⟨f,hf,_,hfs,he⟩ := valid_scalar hV
  have h₀ : V.2.2.1 (Z.q t).1 = 0 := by
    apply Lp.ext
    refine (advection_ae hV hf hfs he hw').trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ..).symm
    exact Eventually.of_forall (hcore.grad_zero hz (curl_velocity hu' hu hf he)
      (hv.turn hr (phase_norm t)).inside)
  have h₁ : Z.r t = -((Z.q t).2.2.1 V.1) := by
    apply Lp.ext
    have h₂ := advection_ae (h.validAt t) (planarCurl_contDiff hw.smooth)
      ((planarCurl_tsupport_subset _).trans hw.inside) (h.curl t) hu
    refine (h.slope t).trans ?_
    refine EventuallyEq.trans ?_ ((Lp.coeFn_neg _).trans h₂.neg).symm
    exact Eventually.of_forall (hcore.transport hv hr t)
  refine ⟨(valid dom).add_mem hV (h.validAt t),?_⟩
  change Z.r t = D.1 - selfAdvection (V + Z.q t)
  rw [hD,expansion,h₀,hb,h₁]
  abel

theorem TurnsWith.orbit (h : TurnsWith dom q v Z)
    (hv : Supported (disk (χ q) r) v) (hr : 0 < r) (hz : disk (χ q) r ⊆ Ω)
    (hs : Steady v) (hV : V ∈ valid dom) (hu : Velocity dom V u) (hu' : ContDiff ℝ ∞ u)
    (hcore : Core u q r 1) (hd : D ∈ valid dom) (hD : D.1 = selfAdvection V) :
    Orbit dom (plus V Z) D (2*π) := by
  refine ⟨hd,h.entire hv hr hz hs hV hu hu' hcore hD,?_,?_,?_⟩
  · intro t
    have he : (Z.q (t+2*π)).1 = (Z.q t).1 := by
      apply Lp.ext
      refine (h.curl _).trans ?_
      simpa only [turningCurl,periodic_phase] using (h.curl t).symm
    simp only [plus,state,Prod.fst_add,he]
  · exact ⟨fun t => u + rotate q (phase t) v,
      (hu'.comp contDiff_snd).add (rotate_phase_smooth hv.smooth q),h.velocity hv hr hz hu⟩
  · obtain ⟨f,hf,hc,hi,he⟩ := valid_scalar hV
    obtain ⟨K,hK,hK',hK''⟩ := uniform_support hv hr
    refine ⟨fun t => f + turningCurl q v t,
      (hf.comp contDiff_snd).add (turningCurl_smooth hv.smooth q),
      tsupport f ∪ K,hc.union hK,union_subset hi (hK'.trans hz),?_⟩
    intro t
    exact ⟨(tsupport_add _ _).trans (union_subset_union_right _
      ((planarCurl_tsupport_subset _).trans (hK'' t))), (Lp.coeFn_add ..).trans (he.add (h.curl t))⟩

theorem TurnsWith.difference (h : TurnsWith dom q v Z)
    (hv : Supported (disk (χ q) r) v) (hr : 0 < r) (hz : disk (χ q) r ⊆ Ω)
    (hs : Steady v) (hd : Disjoint (tsupport v) (tsupport (rotate q (phase (-s)) v))) :
    SteadyDifference (plus V Z) s := by
  intro t
  change selfAdvection (V + Z.q (t-s) - (V + Z.q t)) = 0
  rw [add_sub_add_left_eq_sub]
  exact supported_diff (h.validAt _) (h.validAt _) ((hv.turn hr (phase_norm _)).mono hz)
    ((hv.turn hr (phase_norm _)).mono hz) (h.curl _) (h.curl _) (shifted_steady hv.smooth hs hd t)

end Planar.Interior.TwoDisk
