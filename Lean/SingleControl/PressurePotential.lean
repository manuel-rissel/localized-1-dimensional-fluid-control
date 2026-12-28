module
public import SingleControl.PressureRegion

/-! # A bounded linear choice of pressure for curl-free right hand sides -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {D : Set Vec}

def push (ho : IsOpen Ω) : H Ω →ₗᵢ[ℝ] Spatial.Field Ω :=
  Lp.compMeasurePreservingₗᵢ ℝ vectorEquiv.symm (inverse_volume ho)

theorem pull_push (ho : IsOpen Ω) (u : H Ω) : pull ho (push ho u) = u := by
  apply Lp.ext
  filter_upwards [pull_ae ho (push ho u),(coord_volume ho).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving u (inverse_volume ho))] with x hx hy
  simp only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] at hy
  exact hx.trans hy

def Closed (u : H Ω) : Prop :=
  ∀ v : TestSpace Ω, ⟪u,turnField Ω (testGrad Ω v)⟫_ℝ = 0

theorem potential (dom : Domain Ω Γ) :
    ∃ P : H Ω →L[ℝ] H¹(region Ω),
      (∀ F, (∫ x in region Ω, wkpBaseCoordinateCLM (P F) x) = 0) ∧
        ∀ u, Closed u → pull dom.isOpen (∇ (P u)) = u := by
  obtain ⟨P,hP,hU⟩ := inverse_on_region dom
  let A := P.comp (push dom.isOpen).toContinuousLinearMap
  let B := (pull dom.isOpen).toContinuousLinearMap.comp (wkpGradientCLM.comp A)
  refine ⟨A,fun F => hP _,fun u hu => ?_⟩
  have he (v : H¹(region Ω)) : B (pull dom.isOpen (∇ v)) = pull dom.isOpen (∇ v) := by
    have hv := (pull dom.isOpen).injective (pull_push dom.isOpen (pull dom.isOpen (∇ v)))
    change pull dom.isOpen (∇ (P (push dom.isOpen (pull dom.isOpen (∇ v))))) = _
    rw [hv,hU]
  obtain ⟨q,hq,hk,h⟩ := dom.weakPotential u hu
  change B u = u
  apply tendsto_nhds_unique ((B.continuous.tendsto _).comp h)
  refine h.congr fun n => ?_
  obtain ⟨v,hv⟩ := smooth_pull dom.isOpen (hq n) (hk n)
  exact hv.symm.trans ((he v).symm.trans (congrArg B hv))

end SingleControl.Pressure

