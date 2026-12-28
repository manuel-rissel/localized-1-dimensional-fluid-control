module
public import Boundary.ContinuousVelocity
public import Boundary.EnergyMomentum
public import Boundary.DualDifference
public import Boundary.DifferenceEstimate

/-!
# Existence and stability of the forced velocity with zero controls

The construction starts from a solenoidal tangent datum of finite energy.
Testing the difference of two solutions with its spectral projections
cancels the common force. Only one of the two velocities enters the
exponential factor in the stability estimate.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem Domain.exists_energy_velocity (h : Domain Ω Γ) (hT : 0 < T) (hν : 0 < ν)
    (x : H Ω) (hx : x ∈ Solenoidal Ω) (F : ℝ → H Ω) (hf : MemLp F 2 τ) :
    Nonempty (EnergyVelocity Ω ν T x F) := by
  obtain ⟨m,K,l,w,hw⟩ := h.exists_modal_velocity hT hν x hx F hf
  have hd := ModalVelocity.rhs_memLp hf hw
  obtain ⟨z,hz,h0,hn,ha,he,_⟩ := h.continuous_velocity m x hx w (velocityRHS l ν F w)
    hd (Lp.memLp w) hT.le (ModalVelocity.equations hf hw)
  refine ⟨⟨z,w,hz,h0,hn,Lp.memLp w,ha,?_⟩⟩
  intro K' l' t ht v
  rw [velocityRHS_indep l' l]
  exact h.integrated_all_tests m x z _ ht hd (he t ht) v

namespace EnergyVelocity
variable {x y : H Ω} {F : ℝ → H Ω}

theorem datum (a : EnergyVelocity Ω ν T x F) (hT : 0 ≤ T) : x ∈ Solenoidal Ω :=
  a.initial ▸ a.tangent 0 ⟨le_rfl,hT⟩

theorem dual_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D G : ℝ → E →L[ℝ] ℝ} (hd : MemLp D 2 τ) (hg : MemLp G 2 τ) :
    MemLp (D-G) 2 τ := hd.sub hg

set_option maxHeartbeats 1200000 in
theorem stability (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y F)
    (h : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(a.U - b.U) t‖^2 + ν * (∫ r in (0:ℝ)..t, ‖curl Ω (a.w r - b.w r)‖^2) ≤
      Real.exp (∫ r in (0:ℝ)..t, (4*K^2/ν)*‖b.w r‖^2) * ‖x-y‖^2 := by
  obtain ⟨m⟩ := dirichlet_modes h.isOpen h.bounded
  have hT := ht.1.trans ht.2
  have hx := (Solenoidal Ω).sub_mem (a.datum hT) (b.datum hT)
  have hd := dual_sub (E := X Ω) (a.dual l hf) (b.dual l hf)
  have hw := a.energy.sub b.energy
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : (a.U - b.U) s ∈ Solenoidal Ω :=
    (Solenoidal Ω).sub_mem (a.tangent s hs) (b.tangent s hs)
  have he := h.trajectory_power m (x-y) hx (a.w-b.w)
    (velocityRHS l ν F a.w - velocityRHS l ν F b.w) hd hw (a.U-b.U) hz
    (a.difference_agrees b) (a.difference_mode b h m l hf)
  exact h.difference_dissipation l hν F a.w b.w (a.U-b.U)
    (a.continuous.sub b.continuous) b.energy (a.difference_agrees b) hd hw he t ht

theorem unique (a b : EnergyVelocity Ω ν T x F) (h : Domain Ω Γ)
    (hν : 0 < ν) (hf : MemLp F 2 τ) :
    EqOn a.U b.U (Icc 0 T) ∧ a.w =ᵐ[τ] b.w := by
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  have hu : EqOn a.U b.U (Icc 0 T) := by
    intro t ht
    have he := a.stability b h l hν hf t ht
    rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,Pi.sub_apply] at he
    have hi := intervalIntegral.integral_nonneg (μ := volume) ht.1
      (fun r _ => sq_nonneg ‖curl Ω (a.w r - b.w r)‖)
    have hq : ‖a.U t - b.U t‖^2 ≤ 0 :=
      (le_add_of_nonneg_right (mul_nonneg hν.le hi)).trans he
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a.U t - b.U t)]))
  refine ⟨hu,?_⟩
  filter_upwards [a.agrees,b.agrees,ae_restrict_mem measurableSet_Icc] with t ha hb ht
  exact val_injective h.isOpen (ha.symm.trans ((hu ht).trans hb))

end EnergyVelocity
end LocalizedBoundary
