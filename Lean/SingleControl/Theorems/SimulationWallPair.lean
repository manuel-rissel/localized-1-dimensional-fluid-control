module
public import SingleControl.Theorems.SimulationWallJet
public import SingleControl.ConeBalance

/-! # The viscous and convective terms in the bounded comparison -/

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

open FlowAnalysis.GlobalVectorCalculus (negativeLaplacian_add_gradient_divergence quarterTurn)
open FlowAnalysis.PeriodicStationarity (planarGradient)
open FlowAnalysis.CoreTransportSobolev (transport_contDiff)

variable {hw : ContDiff ℝ ∞ w} {K : ℝ}

theorem Lions.viscous (h : Lions dom hw) (v : X Ω) :
    ⟪val Ω v,value dom (negativeLaplacian_contDiff hw)⟫_ℝ =
      ⟪curl Ω v,curl Ω (state dom hw)⟫_ℝ := by
  let G := read dom (smooth_gradient (planarCurl_contDiff hw)).continuous
  have hG : ⇑G =ᵐ[μ] Spatial.gradient (planarCurl w) := read_ae _ _
  have hg := Planar.WallData.smooth_zero dom (planarCurl_contDiff hw)
    h.wall (state_curl dom hw) hG
  have he : value dom (negativeLaplacian_contDiff hw) = -turnField Ω G := by
    apply Lp.ext
    filter_upwards [value_ae dom (negativeLaplacian_contDiff hw),hG,
      turnField_ae G,Lp.coeFn_neg (turnField Ω G),ae_restrict_mem dom.isOpen.measurableSet]
      with x hx h₁ h₂ h₃ h₄
    have hv : FlowAnalysis.PhysicalStress.divergence w =ᶠ[𝓝 x] (fun _ => 0) :=
      eventuallyEq_of_mem (dom.isOpen.mem_nhds h₄) (fun _ hy => h.div _ hy)
    have hL := negativeLaplacian_add_gradient_divergence hw x
    have hz : planarGradient (FlowAnalysis.PhysicalStress.divergence w) x = 0 := by
      rw [planarGradient,hv.fderiv_eq]
      simp only [fderiv_const_apply,zero_apply]
      rfl
    rw [hz,add_zero] at hL
    rw [hx,Function.comp_apply,hL,h₃,Pi.neg_apply,h₂,h₁,map_neg]
    congr 1
    ext i
    fin_cases i <;> simp [quarterTurn,planarGradient,vectorEquiv_apply,vector]
  rw [he,inner_neg_right,real_inner_comm,Cone.Rough.poisson_pair dom hg,neg_neg,real_inner_comm]

theorem columns (A : Vec →L[ℝ] Vec) (w v : Vec) :
    (∑ i : Fin 2, ⟪A (vectorEquiv (axis i)),w i • v⟫_ℝ) = ⟪A w,v⟫_ℝ := by
  have hw : (∑ i : Fin 2, w i • vectorEquiv (axis i)) = w := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two,vectorEquiv_apply,axis,vector]
  simp_rw [real_inner_smul_right,← real_inner_smul_left,← A.map_smul]
  rw [← sum_inner,← map_sum,hw]

theorem Lions.convection (h : Lions dom hw) (l : VelocityInterpolation Ω K) (v : X Ω) :
    ⟪val Ω v,value dom (transport_contDiff hw hw)⟫_ℝ =
      convectionForm l (state dom hw) (state dom hw) v := by
  let a := state dom hw
  have hi (i : Fin 2) := L2.integrable_inner (𝕜 := ℝ) (a.val i.succ) (l.row i a v)
  have hval : ⇑(val Ω a) =ᵐ[μ] vectorEquiv ∘ w := h.jet.1.symm ▸ value_ae dom hw
  rw [dom.skew_transport l,convectionForm,neg_neg,real_inner_comm]
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [value_ae dom (transport_contDiff hw hw),hval,eventually_all.mpr h.jet.2,
    eventually_all.mpr (fun i => l.row_ae i a v)] with x hx hv he hr
  have hr' (i : Fin 2) : l.row i a v x = val Ω a x i • val Ω v x := hr i
  change _ = ∑ i : Fin 2, ⟪(state dom hw).val i.succ x,l.row i a v x⟫_ℝ
  simp only [he,hr',columns,hv,hx,Function.comp_apply]
  simp only [gradientOperator,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply,transport]

end SingleControl.Theorems.Simulation.Bounded
