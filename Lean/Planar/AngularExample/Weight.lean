module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Equation

/-! # The angular velocity integral and the weighted curl -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open Profile (atCentre angular coreCut)
open ControlFoundations.RadialCutoffs (χ_one χ_zero)
open WallEvolution
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "μ" => volume.restrict Ω
variable {a b B R r σ : ℝ} {o x y z : Plane} {O : Set Plane}
  {g : ℝ → ℝ} {u v : Plane → Plane}

variable {K ν T t : ℝ} {F : ℝ → H Ω} {v₀ W : H Ω}
  {w v : X Ω} {α : ℝ → ℝ} {dom : Domain Ω Γ}

def torqueFlux (p : Four) (u : Plane → Plane) (x : Plane) : Plane :=
  p.eval x • ((u x).2,-(u x).1)

theorem torque_regular (p : Four) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (torqueFlux p u) :=
  p.smooth_eval.smul (hu.snd.prodMk hu.fst.neg)

theorem torque_div (o : Plane) (R : ℝ) (hu : ContDiff ℝ ∞ u) (x : Plane) :
    Green.div (torqueFlux (potential o R) u) x =
      (potential o R).eval x * ((fderiv ℝ u x (1,0)).2 - (fderiv ℝ u x (0,1)).1) +
        ⟪axisField o x,vectorEquiv (u x)⟫_ℝ := by
  have hv := (hu.differentiable (by simp) x).hasFDerivAt
  have hp := ((potential o R).smooth_eval.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (torqueFlux (potential o R) u) _ x :=
    hp.smul (hv.snd.prodMk hv.fst.neg)
  unfold Green.div
  rw [h.fderiv]
  simp [Four.derivative,Four.rigid,potential,axisField,PiLp.inner_apply,Fin.sum_univ_two,
    vectorEquiv_apply,vector]
  ring

theorem torque_smooth (dom : Domain Ω Γ) (hΩ : Ω = disk o R) (hr : 0 < R)
    (q : TestSpace Ω) :
    ⟪(potential o R).scalar dom,q.val⟫_ℝ +
      ⟪val Ω (angularVelocity dom),val Ω (reconstruction dom.curl_bijective q.val)⟫_ℝ = 0 := by
  have hq := representative_represents q
  obtain ⟨s,hs,_,hl,he⟩ := dom.smooth_stream hq.1 hq.2.2.2.symm
  obtain ⟨G,hG⟩ := wallGeometry_flux dom
  rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  let p := potential o R
  refine Eq.trans ?_ ((hG _ (torque_regular p (Extension.field_smooth hs))).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,he,hq.2.2.2,
      axial_value dom ⟨R,hr,hΩ⟩,p.coe_scalar dom] with x hx he' hq' hv hp
    have hv' : val Ω (reconstruction dom.curl_bijective q.val) x =
        vectorEquiv (Extension.field s x) := by
      rw [he',Function.comp_apply,SmoothTrace.field_eq,ContinuousLinearEquiv.apply_symm_apply]
    rw [torque_div o R (Extension.field_smooth hs), (differential hs x (hl x hx)).2,
      hv,hv',hp,hq',Real.inner_apply,mul_comm]
  · have hzero (t : WallParameter) : torqueFlux p (Extension.field s) (G.γ t.val) = 0 := by
      rw [torqueFlux,potential_eq,DiskControl.wall_radius hΩ (G.onWall _),sub_self,zero_div,zero_smul]
    simp [hzero,Transit.area]

theorem torque (dom : Domain Ω Γ) (hΩ : Ω = disk o R) (hr : 0 < R) (v : X Ω) :
    ⟪(potential o R).scalar dom,curl Ω v⟫_ℝ + ⟪val Ω (angularVelocity dom),val Ω v⟫_ℝ = 0 := by
  let P (f : Scalar Ω) := ⟪(potential o R).scalar dom,f⟫_ℝ +
    ⟪val Ω (angularVelocity dom),val Ω (reconstruction dom.curl_bijective f)⟫_ℝ
  have hc : Continuous P := by unfold P; fun_prop
  have hv : P (curl Ω v) = 0 := closure_minimal
    (show range (TestSpace Ω).subtypeL ⊆ {f | P f = 0} from by
      rintro _ ⟨q,rfl⟩
      exact torque_smooth dom hΩ hr q)
    (isClosed_eq hc continuous_const) (testSpace_dense dom.isOpen _)
  simpa only [P,reconstruction_curl] using hv

/-- Formula for the angular moment with the circulation correction. -/
theorem axial_weight (dom : Domain Ω Γ) (hΩ : Ω = disk o R) (hr : 0 < R) (v : X Ω) :
    axial dom (val Ω v) = moment o v - R^2 * circulation v := by
  have hp : (2:ℝ) • (potential o R).scalar dom =
      (inertia o).scalar dom - R^2 • mass.scalar dom := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (2:ℝ) ((potential o R).scalar dom),
      Lp.coeFn_sub ((inertia o).scalar dom) (R^2 • mass.scalar dom),
      Lp.coeFn_smul (R^2) (mass.scalar dom),(potential o R).coe_scalar dom,
      (inertia o).coe_scalar dom,mass.coe_scalar dom] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁,h₂,Pi.smul_apply,Pi.sub_apply,h₃,Pi.smul_apply,h₄,h₅,h₆,
      potential_eq,inertia_eq,mass_eq,smul_eq_mul,smul_eq_mul]
    ring
  have he := congrArg (fun f => ⟪f,curl Ω v⟫_ℝ) hp
  rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left] at he
  change (2:ℝ) * _ = observe dom (inertia o) v - R^2 * observe dom mass v at he
  rw [inertia_identity,mass_identity] at he
  change (-2:ℝ) * ⟪val Ω (angularVelocity dom),val Ω v⟫_ℝ = _
  linarith [torque dom hΩ hr v]

theorem axial_zero_mass (dom : Domain Ω Γ) (ho : diskAt Ω o) {v : X Ω}
    (hc : circulation v = 0) : axial dom (val Ω v) = moment o v := by
  obtain ⟨R,hr,hΩ⟩ := ho
  rw [axial_weight dom hΩ hr,hc,mul_zero,sub_zero]

/-- The precise profile in Example 6.3 can realize the value of
the angular moment at each prescribed terminal target. -/
theorem angular_moment_control (dom : Domain Ω Γ) (ho : diskAt Ω o)
    (ha : 0 < a) (hi : disk 0 (3*a) ⊆ Ω) (h : Placement a σ x y) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[μ] vectorEquiv ∘ balanced a σ o x y ∧
      axial dom (val Ω w) = 0 ∧
      ∀ {ν T Δ ε : ℝ}, 0 < ν → 0 < Δ → Δ < T → ∀ v₀ ∈ Solenoidal Ω,
      ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) → ∀ v : X Ω, 0 < ε →
      ∃ α, Control T Δ α ∧
        ∃ s : InteriorFlow Ω ν T (load F (val Ω w) α), s.U 0 = v₀ ∧
        ∃ y : X Ω, s.U T = val Ω y ∧ ‖y-v‖ < ε ∧
          axial dom (s.U T) = axial dom (val Ω v) := by
  obtain ⟨w,he,_,_,hc,hm,hw⟩ := balanced_control dom ha hi h o
  refine ⟨w,he,(axial_zero_mass dom ho hc).trans hm,?_⟩
  intro ν T Δ ε hν hd ht v₀ hv F hf v hε
  exact axial_control dom hw hν hd ht hv hf v hε

end Planar.Interior.AngularExample
