module
public import SingleControl.IncomingSegment
public import Boundary.DriftSolve
public import Boundary.GradientResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Velocity splitting in the fast equation -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {b ν σ δ r : ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω

variable [pa : GatePair] {c : Chart Ω Γ} {w : HarmonicLifts c} {l : TraceLifts w}
  {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω}

variable {m : Plane → ℝ} {Y : Extension.Flow (closure Ω) m}

def Realizes (l : TraceLifts w) (r : ℝ) (Y : Extension.Flow (closure Ω) m) :=
  ∀ᵐ y ∂μ, vector (Y.Z y) = r • l.velocity.second.val 0 y

theorem total_eq (s : Forward l ν r σ b δ F x) (hσ : 0 < σ) (hδ : 0 < δ)
    (z : ℝ → Scalar Ω) (t : ℝ) :
    total s t = (σ/δ) • injected s z t + z t := by
  rw [injected,Pi.smul_apply,Pi.sub_apply,smul_smul,
    show σ/δ * (δ/σ) = 1 by field_simp,one_smul,sub_add_cancel]

theorem split_velocity (s : Forward l ν r σ b δ F x) (hy : Realizes l r Y)
    (hσ : 0 < σ) (hδ : 0 < δ) (z : ℝ → Scalar Ω) (t : ℝ) :
    let u := fastTime b 1 δ t
    ∀ᵐ y ∂μ, (δ • (l.motion 0 (signal r σ b δ) s.z u).val 0 : H Ω) y -
      coupled w.mean.dom Y σ (injected s z) t y = δ • curlVelocity w.mean.dom (z t) y := by
  intro u
  let V := l.velocity.second.val 0
  let A := curlVelocity w.mean.dom
  let Z := injected s z t
  let k := σ * ψ t * r
  have he : δ • (l.motion 0 (signal r σ b δ) s.z u).val 0 =
      k • V + (σ • A Z + δ • A (z t)) := by
    change δ • ((0:ℝ) • l.velocity.first.val 0 + signal r σ b δ (fastTime b 1 δ t) • V +
      A (total s t)) = _
    rw [zero_smul,zero_add,total_eq s hσ hδ z t,signal_fast r σ b hδ,map_add,map_smul,
      smul_add,smul_add,smul_smul,smul_smul,
      show δ * (σ/δ * ψ t * r) = k by unfold k; field_simp,
      mul_div_cancel₀ _ hδ.ne']
  rw [he]
  filter_upwards [hy,Lp.coeFn_add (k • V) (σ • A Z + δ • A (z t)),
    Lp.coeFn_add (σ • A Z) (δ • A (z t)),Lp.coeFn_smul k V,
    Lp.coeFn_smul σ (A Z),Lp.coeFn_smul δ (A (z t))] with y hy' hx h₁ h₂ h₃ h₄
  change vector (Y.Z y) = r • V y at hy'
  rw [hx,Pi.add_apply,h₁,Pi.add_apply,h₂,h₃,h₄,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    coupled,base,hy',smul_smul,smul_smul,← add_assoc]
  exact add_sub_cancel_left _ _

theorem split_near (s : Forward l ν r σ b δ F x) (hy : Realizes l r Y)
    (hσ : 0 < σ) (hδ : 0 < δ) (hd : Represents s D) {e : ℝ → ℝ}
    (hm : CurlBound w.mean.dom 1 z e) :
    NearDrift D (coupled w.mean.dom Y σ (injected s z))
      (fun t => δ * (1+e t)) 1 1 := by
  refine ⟨((memLp_const (1:ℝ)).add hm.1).const_mul δ,?_⟩
  filter_upwards [hd,hm.2] with t ht he
  have h₀ := he.1
  refine ⟨by positivity,_,ht,?_⟩
  filter_upwards [split_velocity s hy hσ hδ z t,he.2] with y hx hv
  rw [hx,norm_smul,Real.norm_of_nonneg hδ.le,one_mul]
  exact mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_left zero_le_one)) hδ.le

end SingleControl.Reversal
