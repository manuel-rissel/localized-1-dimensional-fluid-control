module
public import SingleControl.Theorems.SimulationForce
public import Planar.WallData.Zero
public import Boundary.StreamJet

/-! # The actual smooth comparison velocity and its weak spatial derivatives -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation.Bounded
open Set Filter MeasureTheory Auxiliary LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open FlowAnalysis.PhysicalStress (transport)
open FlowAnalysis.ViscousProfiles (negativeLaplacian negativeLaplacian_contDiff)
open FlowAnalysis.GlobalBackgroundEvolution (timeDerivative hasDerivAt_timeDerivative)
open Planar.WallData (read read_ae joint_read region)
open Planar.Linearised.Wall (project)
open Planar.Interior.SmoothReturn (Through)
open Energy (gradientOperator)
open UniformReturn (space Window)
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {w z : Plane → Plane}
  {u D : ℝ → Plane → Plane} {s t ν T l L R W M δ : ℝ}
local notation "μ" => volume.restrict Ω

def value (dom : Domain Ω Γ) (hw : ContDiff ℝ ∞ w) : H Ω :=
  Wall.load dom (restriction (region dom) hw.continuous)

theorem value_ae (dom : Domain Ω Γ) (hw : ContDiff ℝ ∞ w) :
    ⇑(value dom hw) =ᵐ[μ] vectorEquiv ∘ w :=
  read_ae dom (vectorEquiv.continuous.comp hw.continuous)

theorem value_cont (dom : Domain Ω Γ) (hu : Smooth u) :
    Continuous (fun t => value dom (slice hu t)) :=
  (Wall.load dom).continuous.comp (restriction_continuous (region dom) hu)

theorem value_sub (dom : Domain Ω Γ) (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z) :
    value dom (hw.sub hz) = value dom hw - value dom hz :=
  map_sub (Wall.load dom) (restriction (region dom) hw.continuous)
    (restriction (region dom) hz.continuous)

def state (dom : Domain Ω Γ) (hw : ContDiff ℝ ∞ w) : X Ω :=
  reconstruction dom.curl_bijective (read dom (planarCurl_contDiff hw).continuous)

theorem state_curl (dom : Domain Ω Γ) (hw : ContDiff ℝ ∞ w) :
    ⇑(curl Ω (state dom hw)) =ᵐ[μ] planarCurl w := by
  rw [state,curl_reconstruction]
  exact read_ae _ _

theorem state_cont (dom : Domain Ω Γ) (hu : Smooth u) :
    Continuous (fun t => state dom (slice hu t)) := by
  have hf := (spatial_joint (u := fun t x => (u t x).1) hu.fst).continuous
  have hg := (spatial_joint (u := fun t x => (u t x).2) hu.snd).continuous
  exact (reconstruction dom.curl_bijective).continuous.comp
    (joint_read dom (fun t => (planarCurl_contDiff (slice hu t)).continuous)
      ((hg.clm_apply continuous_const).sub (hf.clm_apply continuous_const)))

/-- The first hypothesis is weak tangency and incompressibility.
The final two are the pointwise divergence and Lions curl conditions. -/
structure Lions (dom : Domain Ω Γ) (hw : ContDiff ℝ ∞ w) : Prop where
  tangent : value dom hw ∈ Solenoidal Ω
  div : ∀ x ∈ Ω, FlowAnalysis.PhysicalStress.divergence w x = 0
  wall : ∀ x ∈ frontier Ω, planarCurl w x = 0

theorem Lions.jet {hw : ContDiff ℝ ∞ w} (h : Lions dom hw) :
    val Ω (state dom hw) = value dom hw ∧
    ∀ i : Fin 2, ∀ᵐ x ∂μ,
      (state dom hw).val i.succ x = gradientOperator w x (vectorEquiv (axis i)) := by
  obtain ⟨V,hv,hv'⟩ := dom.smooth_jet (vectorEquiv.contDiff.comp hw)
  have he : V.val 0 = value dom hw := Lp.ext (hv.trans (value_ae dom hw).symm)
  let v : X Ω := ⟨V.val,V.property,show V.val 0 ∈ Solenoidal Ω from he.symm ▸ h.tangent⟩
  have hc : v = state dom hw := by
    apply dom.curl_bijective.1
    apply Lp.ext
    filter_upwards [curlJet_ae Ω V.val,hv' 0,hv' 1,state_curl dom hw] with x hx h₁ h₂ hy
    change V.val 1 x = _ at h₁
    change V.val 2 x = _ at h₂
    change curlJet Ω V.val x = _
    rw [hx,hy,h₁,h₂,fderiv_comp x (vectorEquiv.differentiable _)
      (hw.differentiable (by simp) _),vectorEquiv.fderiv]
    have dh := (hw.differentiable (by simp) x).hasFDerivAt
    simp [axis,vectorEquiv_apply,vector,planarCurl,FlowAnalysis.PhysicalStress.directional,
      dh.snd.fderiv,dh.fst.fderiv]
  rw [← hc]
  refine ⟨he,fun i => ?_⟩
  filter_upwards [hv' i] with x hx
  rw [hx,fderiv_comp x (vectorEquiv.differentiable _) (hw.differentiable (by simp) _),
    vectorEquiv.fderiv]
  simp [gradientOperator]

end SingleControl.Theorems.Simulation.Bounded
