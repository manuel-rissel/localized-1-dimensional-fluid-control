module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Velocity
public import Planar.TwoDisk.Separation

/-! # Classical representatives and the quadratic Euler term -/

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

theorem curl_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    planarCurl (u-v) = planarCurl u - planarCurl v := by
  rw [sub_eq_add_neg,curl_add hu (show ContDiff ℝ ∞ (-v) from hv.neg),sub_eq_add_neg,← neg_one_smul ℝ v,curl_smul,
      neg_one_smul]

theorem velocity_add (h : Velocity dom V u) (h' : Velocity dom W v) :
    Velocity dom (V+W) (u+v) := by
  unfold Velocity
  rw [Prod.fst_add,map_add,map_add]
  filter_upwards [Lp.coeFn_add (val Ω (state dom V)) (val Ω (state dom W)),h,h'] with x he h₁ h₂
  change vectorEquiv.symm ((val Ω (state dom V) + val Ω (state dom W)) x) = _
  rw [he,Pi.add_apply,map_add,state,state,h₁,h₂]
  rfl

theorem velocity_smul (h : Velocity dom V u) (a : ℝ) :
    Velocity dom (a • V) (a • u) := by
  unfold Velocity
  rw [Prod.smul_fst,map_smul,map_smul]
  filter_upwards [Lp.coeFn_smul a (val Ω (state dom V)),h] with x he h₁
  change vectorEquiv.symm ((a • val Ω (state dom V)) x) = _
  rw [he,Pi.smul_apply,map_smul,state,h₁]
  rfl

/-- The smooth velocity representative of a valid state has the prescribed
vorticity at every interior point. -/
theorem curl_velocity (hu : ContDiff ℝ ∞ u) (hv : Velocity dom V u)
    (hf : ContDiff ℝ ∞ f) (he : ⇑V.1 =ᵐ[μ] f) : EqOn (planarCurl u) f Ω := by
  obtain ⟨p,hp,_,hl,hval⟩ := dom.smooth_stream hf he
  have hh : u =ᵐ[μ] Extension.field p := by
    filter_upwards [hv,hval] with x hx hy
    rw [← hx,hy]
    simp [vectorEquiv_symm_apply,Extension.field]
  have hu' := Measure.eqOn_open_of_ae_eq hh dom.isOpen hu.continuous.continuousOn
    (Extension.field_smooth hp).continuous.continuousOn
  intro x hx
  rw [curl_congr (show u =ᶠ[𝓝 x] Extension.field p from
    (dom.isOpen.eventually_mem hx).mono fun _ hy => hu' hy),field_curl,← Shifts.lap_eq p hp]
  exact hl x hx

theorem supported_self (hV : V ∈ valid dom) (hu : Supported Ω u)
    (he : ⇑V.1 =ᵐ[μ] planarCurl u) (hs : Steady u) : selfAdvection V = 0 := by
  have h := advection_ae hV (planarCurl_contDiff hu.smooth)
    ((planarCurl_tsupport_subset _).trans hu.inside) he (hu.realize_unique he dom)
  exact Lp.ext (h.trans ((EventuallyEq.of_eq hs).trans (Lp.coeFn_zero ..).symm))

theorem supported_diff (hV : V ∈ valid dom) (hW : W ∈ valid dom)
    (hu : Supported Ω u) (hv : Supported Ω v)
    (he : ⇑V.1 =ᵐ[μ] planarCurl u) (he' : ⇑W.1 =ᵐ[μ] planarCurl v)
    (hs : Steady (u-v)) : selfAdvection (V-W) = 0 := by
  apply supported_self ((valid dom).sub_mem hV hW) (hu.sub hv) _ hs
  rw [curl_sub hu.smooth hv.smooth]
  exact (Lp.coeFn_sub ..).trans (he.sub he')

theorem convection_smul (dom : Domain Ω Γ) (V : Data Ω) (a : ℝ) :
    convection dom (a • V) = (a*a) • convection dom V := by
  unfold convection selfAdvection
  change reconstruction _ ((a • V.2.2.1) (a • V.1)) = _
  rw [smul_apply,map_smul V.2.2.1,smul_smul,map_smul]

/-- Translate a motion by a fixed state. -/
def plus (V : Data Ω) (Y : Motion Ω) : Motion Ω where
  q t := V + Y.q t
  r := Y.r
  cont := continuous_const.add Y.cont
  slope := Y.slope
  deriv t := (Y.deriv t).const_add V.1

theorem expansion (V W : Data Ω) : selfAdvection (V+W) =
    selfAdvection V + V.2.2.1 W.1 + W.2.2.1 V.1 + selfAdvection W := by
  change (V.2.2.1+W.2.2.1) (V.1+W.1) = _
  simp only [add_apply,map_add,selfAdvection]
  abel

end Planar.Interior.TwoDisk
