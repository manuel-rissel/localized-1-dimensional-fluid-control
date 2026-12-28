module

public import Planar.WallData.Continuity

/-! # Construction of the harmonic velocity from the wall primitive -/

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

def stream (ψ : Plane → ℝ) := turn ∘ gradient ψ

theorem stream_smooth (h : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (stream ψ) :=
  turn.contDiff.comp (smooth_gradient h)

theorem stream_deriv (h : ContDiff ℝ ∞ ψ) (x v : Plane) :
    fderiv ℝ (stream ψ) x v = turn (gradMap (fderiv ℝ (fderiv ℝ ψ) x v)) := by
  have h₂ := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  exact congrArg (fun L : Plane →L[ℝ] Vec => L v)
    (turn.hasFDerivAt.comp x (gradMap.hasFDerivAt.comp x h₂.hasFDerivAt)).fderiv

theorem lap_smooth (h : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (planarLap ψ) := by
  have h₂ := (h.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  exact ((h₂.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((h₂.clm_apply contDiff_const).clm_apply contDiff_const)

/-- Sobolev velocity jet of an arbitrary smooth stream, allowing a
nonzero normal velocity. -/
def jet (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ) : H1 Ω :=
  (dom.smooth_jet (stream_smooth h)).choose

theorem jet_value (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ) :
    ⇑((jet dom h).val 0) =ᵐ[μΩ] stream ψ :=
  (dom.smooth_jet (stream_smooth h)).choose_spec.1

theorem jet_partial (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ) (i : Fin 2) :
    ⇑((jet dom h).val i.succ) =ᵐ[μΩ]
      fun x => turn (gradMap (fderiv ℝ (fderiv ℝ ψ) x (axis i))) :=
  ((dom.smooth_jet (stream_smooth h)).choose_spec.2 i).trans
    (Eventually.of_forall fun x => stream_deriv h x _)

theorem jet_curl (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ) :
    curlJet Ω (jet dom h).val = read dom (lap_smooth h).continuous := by
  apply Lp.ext
  filter_upwards [curlJet_ae Ω (jet dom h).val,jet_partial dom h 0,jet_partial dom h 1,
    read_ae dom (lap_smooth h).continuous] with x hc h₀ h₁ he
  change (jet dom h).val 1 x = _ at h₀
  change (jet dom h).val 2 x = _ at h₁
  rw [he,hc,h₀,h₁]
  simp [axis,planarLap]

/-- Harmonic correction of a stream with the given boundary primitive. -/
def potential (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ) : H1 Ω :=
  jet dom h - dom.tangent (read dom (lap_smooth h).continuous)

theorem curl_tangent (dom : Domain Ω Γ) (w : Scalar Ω) :
    curlJet Ω (dom.tangent w).val = w := curl_reconstruction dom.curl_bijective w

theorem potential_curl (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ) :
    curlJet Ω (potential dom h).val = 0 := by
  rw [potential,Submodule.coe_sub,map_sub,curl_tangent,jet_curl,sub_self]

theorem harmonic_stream (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ EqOn u ψ (frontier Ω) ∧
      (∀ x ∈ Ω, planarLap u x = 0) ∧
      ⇑((potential dom h).val 0) =ᵐ[μΩ] stream u := by
  obtain ⟨a,ha,hw,hl,hv⟩ := dom.smooth_stream (lap_smooth h) (read_ae dom (lap_smooth h).continuous)
  have hp (x : Plane) : fderiv ℝ (ψ-a) x = fderiv ℝ ψ x - fderiv ℝ a x :=
    fderiv_sub (h.differentiable (by simp) x) (ha.differentiable (by simp) x)
  refine ⟨ψ-a,h.sub ha,fun x hx => by rw [Pi.sub_apply,hw x hx,sub_zero],?_,?_⟩
  · intro x hx
    have hd := fderiv_sub ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      ((ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    have he : fderiv ℝ (ψ-a) = fderiv ℝ ψ - fderiv ℝ a := funext hp
    have ht : planarLap a x = planarLap ψ x := hl x hx
    unfold planarLap at *
    rw [he,hd]
    simp only [sub_apply]
    linarith
  · let b := read dom (lap_smooth h).continuous
    change ⇑((jet dom h).val 0 - val Ω (reconstruction dom.curl_bijective b)) =ᵐ[μΩ] _
    filter_upwards [Lp.coeFn_sub ((jet dom h).val 0) (val Ω (reconstruction dom.curl_bijective b)),
      jet_value dom h,hv] with x he hj hv
    rw [he,Pi.sub_apply,hj,hv]
    change turn (gradMap (fderiv ℝ ψ x)) - turn (gradMap (fderiv ℝ a x)) =
      turn (gradMap (fderiv ℝ (ψ-a) x))
    rw [hp,map_sub,map_sub]

end Planar.WallData
