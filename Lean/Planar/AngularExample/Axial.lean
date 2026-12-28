module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Explicit

/-! # The rotation test in the variational momentum equation -/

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

/-- The ambient rotation defining the moment. -/
def axisField (o x : Plane) := turn (vectorEquiv (x-o))

def angularVelocity (dom : Domain Ω Γ) : X Ω :=
  reconstruction dom.curl_bijective ((2:ℝ) • mass.scalar dom)

theorem axial_curl (dom : Domain Ω Γ) :
    curl Ω (angularVelocity dom) = (2:ℝ) • mass.scalar dom :=
  curl_reconstruction dom.curl_bijective _

def potential (o : Plane) (R : ℝ) : Four :=
  ⟨(Profile.sq o - R^2)/2,-o.1,-o.2,1/2⟩

theorem potential_eq (o : Plane) (R : ℝ) (x : Plane) :
    (potential o R).eval x = (Profile.sq (x-o) - R^2)/2 := by
  simp [potential,Four.eval,Profile.sq]
  ring

theorem potential_rot (o : Plane) (R : ℝ) :
    turn ∘ gradient (potential o R).eval = axisField o := by
  funext x
  apply congrArg turn
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Four.derivative,Four.rigid,potential,vectorEquiv_apply,vector] <;> ring

theorem axial_value (dom : Domain Ω Γ) (ho : diskAt Ω o) :
    ⇑(val Ω (angularVelocity dom)) =ᵐ[μ] axisField o := by
  obtain ⟨R,_,h⟩ := ho
  rw [← potential_rot o R]
  apply laplace_reconstruction dom (potential o R).smooth_eval
  · intro x hx
    rw [potential_eq,DiskControl.wall_radius h hx,sub_self,zero_div]
  · filter_upwards [Lp.coeFn_smul (2:ℝ) (mass.scalar dom),mass.coe_scalar dom] with x hx hm
    rw [hx,Pi.smul_apply,smul_eq_mul,hm,mass_eq,← coordinate_eq_planarLap,coordinate_four]
    norm_num [potential]

theorem axial_grad (dom : Domain Ω Γ) (ho : diskAt Ω o) (i : Fin 2) :
    ⇑((angularVelocity dom).val i.succ) =ᵐ[μ] fun _ => turn (vectorEquiv (axis i)) := by
  have hs : ContDiff ℝ ∞ (axisField o) :=
    turn.contDiff.comp (vectorEquiv.contDiff.comp (contDiff_id.sub contDiff_const))
  let j : H1 Ω := ⟨(angularVelocity dom).val,(angularVelocity dom).property.1⟩
  obtain ⟨a,ha,hv⟩ := dom.background_of_value (j := j) hs (axial_value dom ho)
  have hg := a.grad i
  rw [ha,hv] at hg
  refine hg.trans (Eventually.of_forall ?_)
  intro x
  have hd := (turn.hasFDerivAt.comp x (vectorEquiv.hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const o))).fderiv
  exact congrArg (fun L : Plane →L[ℝ] Vec => L (axis i)) hd

/-- The angular moment is continuous on the entire energy space. -/
def axial (dom : Domain Ω Γ) : H Ω →L[ℝ] ℝ :=
  (-2:ℝ) • innerSL ℝ (val Ω (angularVelocity dom))

theorem axial_eq (dom : Domain Ω Γ) (ho : diskAt Ω o) (W : H Ω) :
    axial dom W = -2 * ∫ x in Ω, ⟪axisField o x,W x⟫_ℝ := by
  change (-2:ℝ) * ⟪val Ω (angularVelocity dom),W⟫_ℝ = _
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [axial_value dom ho] with x hx using congrArg (⟪·,W x⟫_ℝ) hx

theorem axial_compact (dom : Domain Ω Γ) (ho : diskAt Ω o) (hu : Supported Ω u)
    (hw : ⇑W =ᵐ[μ] vectorEquiv ∘ u) : axial dom W = momentum o u := by
  rw [axial_eq dom ho,momentum]
  congr 1
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) ?_)
  · apply integral_congr_ae
    filter_upwards [hw] with x hx
    simp [hx,axisField,PiLp.inner_apply,Fin.sum_univ_two,angular,vectorEquiv_apply,vector]
    ring
  · intro x hx
    simp [angular,image_eq_zero_of_notMem_tsupport (mt (@hu.inside x) hx)]

theorem axial_convection (dom : Domain Ω Γ) (ho : diskAt Ω o) (l : VelocityInterpolation Ω K)
    (v : X Ω) : convectionForm l v v (angularVelocity dom) = 0 := by
  rw [convectionForm,Fin.sum_univ_two,neg_eq_zero,← eq_neg_iff_add_eq_zero,
    L2.inner_def,L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [axial_grad dom ho 0,axial_grad dom ho 1,l.row_ae 0 v v,
    l.row_ae 1 v v] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  simp [PiLp.inner_apply,Fin.sum_univ_two,vectorEquiv_apply,vector,axis]
  ring

end Planar.Interior.AngularExample
