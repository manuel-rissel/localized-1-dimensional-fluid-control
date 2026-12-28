module
public import SingleControl.JumpEnergyConvection

/-! # Energy comparison on one bounded-domain interval -/
@[expose] public noncomputable section
namespace SingleControl.JumpEnergy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Linearised.Wall
open scoped InnerProductSpace Topology ContDiff
variable {Ω Γ : Set Plane} {K ν T t : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μ" => volume.restrict Ω

theorem power (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (F G : ℝ → H Ω) (u v : ℝ → X Ω) (t M : ℝ)
    (hg : convectionForm l (u t - v t) (u t - v t) (v t) ≤ M * ‖val Ω (u t - v t)‖^2) :
    (velocityRHS l ν F u - velocityRHS l ν G v) t (u t - v t) +
      ν * ‖curl Ω (u t - v t)‖^2 ≤
      M * ‖val Ω (u t - v t)‖^2 + ‖project Ω (F t - G t)‖ * ‖val Ω (u t - v t)‖ := by
  have hd : ⟪curl Ω (u t - v t),curl Ω (u t)⟫_ℝ -
      ⟪curl Ω (u t - v t),curl Ω (v t)⟫_ℝ = ‖curl Ω (u t - v t)‖^2 := by
    rw [← inner_sub_right,← (curl Ω).map_sub,real_inner_self_eq_norm_sq]
  have hw := real_inner_le_norm (val Ω (u t - v t)) (project Ω (F t - G t))
  have he : ⟪val Ω (u t - v t),project Ω (F t - G t)⟫_ℝ =
      ⟪val Ω (u t - v t),F t - G t⟫_ℝ :=
    project_inner _ ⟨_,val_mem Ω _⟩
  rw [he,inner_sub_right,mul_comm] at hw
  rw [← dom.transport_difference l] at hg
  rw [Pi.sub_apply,sub_apply,velocityRHS_apply,velocityRHS_apply]
  linear_combination hw + hg - ν * hd

variable {x y : H Ω} {F G : ℝ → H Ω} {M : ℝ → ℝ}

theorem bounded (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y G)
    (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hν : 0 ≤ ν)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ)
    (A : ℝ → Plane → Vec →L[ℝ] Vec)
    (hv : ∀ᵐ s ∂τ, ∀ i : Fin 2, ∀ᵐ z ∂μ,
      (b.w s).val i.succ z = A s z (vectorEquiv (axis i)))
    (hm : IntegrableOn M (Icc 0 T)) (hm' : ∀ᵐ s ∂τ, 0 ≤ M s)
    (hA : ∀ᵐ s ∂τ, ∀ᵐ z ∂μ, ‖A s z‖ ≤ M s) (ht : t ∈ Icc 0 T) :
    ‖a.U t - b.U t‖ ≤ Real.exp (∫ r in (0:ℝ)..t, M r) *
      (‖x-y‖ + ∫ r in (0:ℝ)..T, ‖project Ω (F r - G r)‖) := by
  have hT := ht.1.trans ht.2
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : (a.U - b.U) s ∈ Solenoidal Ω :=
    (Solenoidal Ω).sub_mem (a.tangent s hs) (b.tangent s hs)
  have hx := (Solenoidal Ω).sub_mem (a.datum hT) (b.datum hT)
  have hd := EnergyVelocity.dual_sub (E := X Ω) (a.dual l hf) (b.dual l hg)
  have hw := a.energy.sub b.energy
  let D := velocityRHS l ν F a.w - velocityRHS l ν G b.w
  have he := dom.trajectory_power m (x-y) hx (a.w-b.w) D hd hw (a.U-b.U) hz
    (a.difference_agrees b) (a.difference_mode_forces b dom m l hf hg)
  have hr := ((project Ω).comp_memLp' (hf.sub hg)).integrable (by norm_num)
  refine residual_bound (q := fun s => ‖(a.U-b.U) s‖) (R := fun s => ‖project Ω (F s-G s)‖)
    (p := fun s => 2 * D s ((a.w-b.w) s)) hT (norm_nonneg (x-y))
    ((power_integrable hd hw).const_mul 2) hm hr.norm hm' (Eventually.of_forall fun _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _) (a.continuous.sub b.continuous).norm ?_ ?_ ht
  · intro s hs
    rw [intervalIntegral.integral_const_mul]
    exact he s hs
  filter_upwards [a.difference_agrees b,hv,hA] with s hs hg' ha
  rw [hs]
  have hb := power (ν := ν) dom l F G a.w b.w s (M s)
    (convection l _ _ (A s) hg' ha)
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg hν (sq_nonneg _))).trans hb) (by norm_num)

end SingleControl.JumpEnergy

