module

public import SingleControl.PulseLiftCancel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Cancellation of the physical transport after subtraction of a lift
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {U z W : Scalar Ω} {G D V P : H Ω}
  {B a b : ℝ} {dom : Domain Ω Γ}

def Wind (V : H Ω) : Prop :=
  ∃ M : Scalar Ω →L[ℝ] H Ω, DriftMultiplier M ∧
    ∀ u, ⇑(M u) =ᵐ[volume.restrict Ω] fun x => u x • V x

theorem Wind.free (h : Wind V) (dom : Domain Ω Γ) : DivergenceFree V := by
  obtain ⟨M,⟨V',hm,hf⟩,ha⟩ := h
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hc := memLp_const (μ := volume.restrict Ω) (p := 2) (1:ℝ)
  let u := hc.toLp _
  have he : V' = V := by
    apply Lp.ext
    filter_upwards [hm u,ha u,hc.coeFn_toLp] with x h₁ h₂ h₃
    have h₄ : u x = 1 := h₃
    rw [h₄,one_smul] at h₁ h₂
    exact h₁.symm.trans h₂
  exact he ▸ hf

def air (dom : Domain Ω Γ) (W : Scalar Ω) (V : H Ω) (b : ℝ) :=
  recover dom W + b • V

theorem Wind.air_free (h : Wind V) (dom : Domain Ω Γ) (W : Scalar Ω) (b : ℝ) :
    DivergenceFree (air dom W V b) := by
  intro q hq kq sq
  have he : recover dom W ∈ Solenoidal Ω := val_mem Ω _
  rw [air,inner_add_right,real_inner_smul_right,he q hq kq,h.free dom q hq kq sq,
    mul_zero,add_zero]

def Transports (U : Scalar Ω) (Y P : H Ω) : Prop :=
  ∀ᵐ x ∂volume.restrict Ω, P x = U x • Y x

theorem Wind.cancel (h : Wind V) (hg : DirichletGraph U G)
    (hp : Transports U (air dom W V b) P) : ⟪G,P⟫_ℝ = 0 := by
  obtain ⟨M,hm,hv⟩ := h
  obtain ⟨_,⟨l⟩⟩ := dom.velocity_interpolation
  let u := reconstruction dom.curl_bijective W
  have he : P = advect u U + b • M U := by
    apply Lp.ext
    filter_upwards [hp,advect_ae l u hg,hv U,Lp.coeFn_add (advect u U) (b • M U),
      Lp.coeFn_smul b (M U),Lp.coeFn_add (recover dom W) (b • V),Lp.coeFn_smul b V]
      with x hx ha hb h₁ h₂ h₃ h₄
    rw [hx,air,h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,Pi.add_apply,h₄,Pi.smul_apply,
      ha,hb,smul_add,smul_comm b]
    rfl
  rw [he,inner_add_right,real_inner_smul_right,hm.cancel hg,dom.advect_cancel u hg,
    mul_zero,add_zero]

theorem Wind.remove (h : Wind V) (hl : SmoothLift z D B) (hg : DirichletGraph U G)
    (hp : Transports (U+a • z) (air dom W V b) P) :
    ⟪G,P-a • Flux.term z (air dom W V b)⟫_ℝ = 0 := by
  apply h.cancel hg (dom := dom) (W := W) (b := b)
  filter_upwards [hp,(hl.product (air dom W V b)).ae,Lp.coeFn_add U (a • z),Lp.coeFn_smul a z,
    Lp.coeFn_smul a (Flux.term z (air dom W V b)),Lp.coeFn_sub P (a • Flux.term z (air dom W V b))]
    with x hx hm h₁ h₂ h₃ h₄
  rw [h₄,Pi.sub_apply,hx,h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,Pi.smul_apply,hm,
    add_smul,smul_eq_mul,mul_smul,add_sub_cancel_right]

end SingleControl.Pulse.Cartesian.SlotEnergy
