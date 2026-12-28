module
public import SingleControl.EnergyTable
public import Planar.Linearised.WallStress
public import Planar.Linearised.WallProjection
public import Planar.Linearised.WallHodge
public import Boundary.SmoothCutoff

/-! # The mixed Euler operator in the velocity energy pairing -/
@[expose] public noncomputable section
namespace SingleControl.Energy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution AngularExample Shifts
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 1200000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {kind : Forcing}
  {W : Set (X Ω)} {o : Plane} {v : X Ω}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V}
local notation "μ" => volume.restrict Ω

open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open FlowAnalysis.PhysicalStress (transport mixedStress stressDivergence
  mixedStress_divergence_of_solenoidal)
open Planar.Linearised.Wall
open WallData (read read_ae)
variable {Y Z : Data Ω} {u k : Plane → Plane}

theorem velocity_value (h : Velocity dom Y u) :
    ⇑(curlVelocity dom Y.1) =ᵐ[μ] vectorEquiv ∘ u := by
  filter_upwards [h] with x hx
  change vectorEquiv.symm (curlVelocity dom Y.1 x) = u x at hx
  rw [Function.comp_apply,← hx,ContinuousLinearEquiv.apply_symm_apply]

theorem velocity_hodge (hY : Y ∈ valid dom) (hu : ContDiff ℝ ∞ u) (h : Velocity dom Y u) :
    (∀ x ∈ Ω, FlowAnalysis.PhysicalStress.divergence u x = 0) ∧
      ⇑Y.1 =ᵐ[μ] planarCurl u := by
  obtain ⟨f,hf,_,_,he⟩ := valid_scalar hY
  have hodge' := hodge dom Y.1 f hf.continuous he u hu (by
    filter_upwards [h] with x hx
    change vectorEquiv.symm (curlVelocity dom Y.1 x) = u x at hx
    rw [← hx,vectorEquiv_symm_apply]
    ext i
    fin_cases i <;> simp)
  exact ⟨hodge'.1,he.trans ((ae_restrict_mem dom.isOpen.measurableSet).mono fun x hx =>
    (hodge'.2 hx).symm)⟩

theorem derivative_ae (hY : Y ∈ valid dom) (hu : ContDiff ℝ ∞ u)
    (h : Velocity dom Y u) (h' : Velocity dom Z k) :
    ⇑(Y.2.2.1 Z.1) =ᵐ[μ] fun x => fderiv ℝ (planarCurl u) x (k x) := by
  obtain ⟨f,hf,_,hi,he⟩ := valid_scalar hY
  refine (advection_ae hY hf hi he h').trans ?_
  have hcurl := TwoDisk.curl_velocity hu h hf he
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  rw [(eventuallyEq_of_mem (dom.isOpen.mem_nhds hx) hcurl).fderiv_eq]

theorem projected_mixed (hY : Y ∈ valid dom) (hZ : Z ∈ valid dom)
    (hu : ContDiff ℝ ∞ u) (hk : ContDiff ℝ ∞ k)
    (h : Velocity dom Y u) (h' : Velocity dom Z k) :
    ∃ F : H Ω, (⇑F =ᵐ[μ] fun x => vectorEquiv (transport u k x + transport k u x)) ∧
      project Ω F = curlVelocity dom (linearized Y Z) := by
  have hd := (velocity_hodge hY hu h).1
  have hd' := (velocity_hodge hZ hk h').1
  obtain ⟨F,hF⟩ := field_of_smooth dom _ (stress_smooth hu hk)
  refine ⟨F,?_,project_smooth dom _ (stress_smooth hu hk) F hF _ ?_⟩
  · filter_upwards [hF,ae_restrict_mem dom.isOpen.measurableSet] with x hx hmem
    rw [hx,mixedStress_divergence_of_solenoidal (hu.differentiable (by simp) x)
      (hk.differentiable (by simp) x) (hd x hmem) (hd' x hmem),vectorEquiv_apply]
    ext i
    fin_cases i <;> simp [vector]
  · refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [derivative_ae hY hu h h',derivative_ae hZ hk h' h,
      ae_restrict_mem dom.isOpen.measurableSet] with x hx hx' hmem
    rw [Pi.add_apply,hx,hx',stress_curl dom hu hk hd hd' _ hmem]

theorem transport_cancel (hk : ContDiff ℝ ∞ k) (h : Velocity dom Y u) :
    (∫ x in Ω, ⟪vectorEquiv (k x),vectorEquiv (transport u k x)⟫_ℝ) = 0 := by
  let f := fun x => ⟪vectorEquiv (k x),vectorEquiv (k x)⟫_ℝ
  have hk' := vectorEquiv.contDiff.comp hk
  have hf : ContDiff ℝ ∞ f := hk'.inner ℝ hk'
  obtain ⟨g,hg,hc,_,he,_⟩ := smooth_restriction dom.bounded.isCompact_closure
    isOpen_univ (subset_univ _) hf.contDiffOn
  have hz := (mem_solenoidal_iff _ _).mp (val_mem Ω (state dom Y)) g hg hc
  refine (mul_eq_zero.mp (show (2:ℝ) * _ = 0 from ?_)).resolve_left two_ne_zero
  rw [← integral_const_mul,← hz]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,h] with x hx hv
  have he' : g =ᶠ[𝓝 x] f := eventuallyEq_of_mem
    (mem_of_superset (dom.isOpen.mem_nhds hx) subset_closure) he
  have hder := vectorEquiv.hasFDerivAt.comp x ((hk.differentiable (by simp) x).hasFDerivAt)
  change vectorEquiv.symm (val Ω (state dom Y) x) = u x at hv
  rw [grad_dot,he'.fderiv_eq,hv]
  unfold f
  erw [(hder.inner ℝ hder).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply,ContinuousLinearEquiv.coe_coe,Function.comp_apply,transport]
  rw [real_inner_comm (vectorEquiv (fderiv ℝ k x (u x))),two_mul]

def gradientOperator (u : Plane → Plane) (x : Plane) : Vec →L[ℝ] Vec :=
  vectorEquiv.toContinuousLinearMap.comp
    ((fderiv ℝ u x).comp vectorEquiv.symm.toContinuousLinearMap)

theorem mixed_energy (hY : Y ∈ valid dom) (hZ : Z ∈ valid dom)
    (hu : ContDiff ℝ ∞ u) (h : Velocity dom Y u)
    {M : ℝ} (hM : ∀ x ∈ Ω, ‖gradientOperator u x‖ ≤ M) :
    |⟪curlVelocity dom Z.1,curlVelocity dom (linearized Y Z)⟫_ℝ| ≤
      M * ‖curlVelocity dom Z.1‖^2 := by
  obtain ⟨k,hk,h'⟩ := smooth_velocity hZ
  obtain ⟨F,hF,hp⟩ := projected_mixed hY hZ hu hk h h'
  let W := curlVelocity dom Z.1
  let A := fun x => ⟪vectorEquiv (k x),vectorEquiv (transport u k x)⟫_ℝ
  let B := fun x => ⟪vectorEquiv (k x),vectorEquiv (transport k u x)⟫_ℝ
  have hic : Integrable A μ ∧ Integrable B μ := by
    have hi {g : Plane → ℝ} (hg : Continuous g) : Integrable g μ :=
      (hg.continuousOn.integrableOn_compact dom.bounded.isCompact_closure).mono_set subset_closure
    have h₁ := hu.continuous_fderiv (by simp)
    have h₂ := hk.continuous_fderiv (by simp)
    have h₃ := hk.continuous
    have h₄ := hu.continuous
    constructor
    · apply hi; unfold A transport; fun_prop
    · apply hi; unfold B transport; fun_prop
  have hW : W ∈ Solenoidal Ω := val_mem Ω (state dom Z)
  have he : ⟪W,curlVelocity dom (linearized Y Z)⟫_ℝ = ∫ x in Ω, B x := by
    rw [← hp,project_inner F ⟨W,hW⟩,L2.inner_def]
    have hz : ∫ x in Ω, A x = 0 := transport_cancel hk h
    rw [← zero_add (∫ x in Ω, B x),← hz,← integral_add hic.1 hic.2]
    apply integral_congr_ae
    filter_upwards [velocity_value h',hF] with x hx hy
    unfold W
    rw [hx,hy,map_add,inner_add_right]
    rfl
  rw [he,← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  apply integral_mono_ae hic.2.abs ((L2.integrable_inner _ _).const_mul M)
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,velocity_value h'] with x hx hv
  rw [hv,Function.comp_apply,real_inner_self_eq_norm_sq]
  have hab : gradientOperator u x (vectorEquiv (k x)) = vectorEquiv (transport k u x) := by
    simp [gradientOperator,transport]
  unfold B
  rw [← hab]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hn := ((gradientOperator u x).le_opNorm (vectorEquiv (k x))).trans
    (mul_le_mul_of_nonneg_right (hM _ hx) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (by ring)

end SingleControl.Energy
