module
public import SingleControl.UniformReturnReach
public import Boundary.StabilityConstant
public import Boundary.CausalEnergy
public import Boundary.StrongEvolution

/-! Uniform dissipation, work and stability bounds. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}

variable {F G : ℝ → H Ω} {x y : H Ω} {d : ℝ}

theorem square_mass (hF : MemLp F 2 τ) (hG : MemLp G 2 τ) (hT : 0 ≤ T)
    (hB : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ ‖F t‖ + C) :
    (∫ t in (0:ℝ)..T, ‖G t‖^2) ≤ 2 * ((∫ t in (0:ℝ)..T, ‖F t‖^2) + T * C^2) := by
  have hi (w : ℝ → H Ω) (hw : MemLp w 2 τ) :
      IntervalIntegrable (fun t => ‖w t‖^2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hw.integrable_norm_pow (by norm_num))
  have he := (hi F hF).add (intervalIntegrable_const (c := C^2))
  have hle (t : ℝ) (ht : t ∈ Icc 0 T) : ‖G t‖^2 ≤ 2 * (‖F t‖^2 + C^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2).trans
    linarith only [sq_nonneg (‖F t‖ - C)]
  have hb := intervalIntegral.integral_mono_on hT (hi G hG) (he.const_mul 2) hle
  rwa [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hi F hF)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hb

theorem part_cost (hF : MemLp F 2 τ) (hab : Window T a b) :
    (∫ s in (0:ℝ)..(b-a), ‖F (a+s)‖^2) = (∫ s in a..b, ‖F s‖^2) ∧
    (∫ s in a..b, ‖F s‖^2) ≤ (∫ s in (0:ℝ)..T, ‖F s‖^2) := by
  constructor
  · rw [intervalIntegral.integral_comp_add_left (f := fun t => ‖F t‖^2),add_zero,add_sub_cancel]
  · apply intervalIntegral.integral_mono_interval hab.1 hab.2.1.le hab.2.2
      (Eventually.of_forall fun _ => sq_nonneg _)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le
      (hab.1.trans (hab.2.1.le.trans hab.2.2))).mpr (hF.integrable_norm_pow (by norm_num))

private def still (dom : Domain Ω Γ) (ν T : ℝ) :
    EnergyVelocity Ω ν T 0 (fun _ => 0) where
  U _ := 0
  w _ := 0
  initial := rfl
  continuous := continuousOn_const
  tangent _ _ := (Solenoidal Ω).zero_mem
  energy := MemLp.zero
  agrees := Eventually.of_forall fun _ => (map_zero _).symm
  equation := by
    intro K l t _ v
    have h0 : convectionForm l 0 0 v = 0 := by
      rw [dom.skew_transport]
      simp [convectionForm]
    simp [velocityRHS_apply,h0]

def budget (l T M C : ℝ) := Real.exp T * (M^2 + C) / l

theorem curl_cost (dom : Domain Ω Γ) (hl : 0 < l) (hν : l ≤ ν) (hd : 0 ≤ d) (hdT : d ≤ T)
    (a : EnergyVelocity Ω ν d x F) (hf : MemLp F 2 (volume.restrict (Icc (0:ℝ) d)))
    (hx : ‖x‖ ≤ M) (hc : (∫ r in (0:ℝ)..d, ‖F r‖^2) ≤ C) :
    (∫ r in Icc (0:ℝ) d, ‖curl Ω (a.w r)‖^2) ≤ budget l T M C := by
  obtain ⟨_,⟨k⟩⟩ := dom.velocity_interpolation
  have he := a.forced_stability (still dom ν d) dom k (hl.trans_le hν) hf MemLp.zero
    d (right_mem_Icc.mpr hd)
  simp only [still,Pi.sub_apply,sub_zero,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),
    mul_zero,add_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at he
  rw [intervalIntegral.integral_of_le hd,← integral_Icc_eq_integral_Ioc] at he
  rw [budget,le_div_iff₀ hl,mul_comm]
  have hi : 0 ≤ (∫ r in (0:ℝ)..d, ‖F r‖^2) :=
    intervalIntegral.integral_nonneg hd (fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right hν (integral_nonneg (fun _ => sq_nonneg _))).trans
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (he.trans
      (mul_le_mul (Real.exp_le_exp.mpr hdT)
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) hc)
        (add_nonneg (sq_nonneg _) hi) (Real.exp_pos _).le)))

end Bounded
end SingleControl.UniformReturn
