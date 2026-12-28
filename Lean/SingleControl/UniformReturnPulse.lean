module
public import SingleControl.UniformReturnNet
public import SingleControl.UniformReturnRamp

/-! Kinetic error for a prescribed direct pulse. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}

variable {g : ℝ → ℝ} {d : ι → ℝ} {D Q : Data Ω} {α : ℝ} {x y : Solenoidal Ω}

def rampPath (Q D : Data Ω) (g : ℝ → ℝ) (a α t : ℝ) : Data Ω :=
  Q + (α * g (a+t)) • D

def rampSlope (D : Data Ω) (g : ℝ → ℝ) (a α t : ℝ) : Scalar Ω :=
  (α * deriv g (a+t)) • D.1

theorem load_error (dom : Domain Ω Γ) (hD : curlVelocity dom D.1 = ∑ i, d i • val Ω (w i))
    (q : Parameters Ω l L R T) (Q : Data Ω) (α a t : ℝ) :
    Multiple.drive q.F w (stroke d g α) (a+t) -
      required dom q.ν (rampPath Q D g a α) (rampSlope D g a α) t =
    q.F (a+t) + curlVelocity dom (drift q.ν (rampPath Q D g a α t)) := by
  have h : (∑ i, stroke d g α i (a+t) • val Ω (w i)) =
      curlVelocity dom (rampSlope D g a α t) := by
    rw [rampSlope,map_smul,hD,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [stroke,Pi.smul_apply,smul_eq_mul,smul_smul,mul_right_comm]
  rw [Multiple.drive,h,required,map_sub]
  abel

theorem pulse_error (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K) (hl : 0 < l)
    (hab : Window T a b) (hg : Ramp a b g)
    (hQ : Q ∈ valid dom) (hD : D ∈ valid dom)
    (hd : curlVelocity dom D.1 = ∑ i, d i • val Ω (w i))
    (q : Parameters Ω l L R T)
    (hC : ∀ t, ‖state dom (rampPath Q D g a α t)‖ ≤ C ∧
      ‖curlVelocity dom (drift q.ν (rampPath Q D g a α t))‖ ≤ C)
    (he : End q.ν a b (Multiple.drive q.F w (stroke d g α)) x y) :
    dist y (energy Ω (state dom Q) + α • energy Ω (state dom D)) ^ 2 ≤
      Real.exp (1 + (b-a) * (4 * K^2 / l * C^2)) *
        (dist x (energy Ω (state dom Q)) ^ 2 + (b-a) * (2 * (R^2 + (b-a)*C^2))) := by
  let P := rampPath Q D g a α
  let r := rampSlope D g a α
  have hP : Continuous P := continuous_const.add
    ((continuous_const.mul (hg.smooth.continuous.comp (continuous_const.add continuous_id))).smul
      continuous_const)
  have hr : Continuous r := (continuous_const.mul
    ((hg.smooth.continuous_deriv (by simp)).comp
      (continuous_const.add continuous_id))).smul continuous_const
  have hp (t : ℝ) : HasDerivAt (fun s => (P s).1) (r t) t :=
    ((hg.deriv α t).smul_const D.1).const_add Q.1
  have hv (t : ℝ) (_ : t ∈ Icc 0 (b-a)) : P t ∈ valid dom :=
    (valid dom).add_mem hQ ((valid dom).smul_mem _ hD)
  obtain ⟨p,hp'⟩ := he
  have ht := sub_pos.mpr hab.2.1
  have hf := shift_force hab.1 hab.2.1.le hab.2.2 (drive_mem q w (hg.commands d) α)
  have hm := required_mem dom q.ν (b-a) hP hr
  have hw := track p (reference dom q.ν (b-a) hP hr hp hv) dom k ht
    (C := 4 * K^2 / l * C^2) (by positivity) hf hm
    (fun t _ => growth_bound k hl q.band.1 (hC t).1) ht.le
  have hs := shift_force hab.1 hab.2.1.le hab.2.2 q.mem
  have hd' := square_mass hs (hf.sub hm) ht.le (C := C) (by
    intro t _
    rw [Pi.sub_apply,load_error dom hd]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hC t).2))
  obtain ⟨h₁,h₂⟩ := part_cost q.mem hab
  rw [h₁] at hd'
  have h₀ : (P 0).1 = Q.1 := by
    dsimp only [P,rampPath,Prod.fst_add,Prod.smul_fst]
    rw [add_zero,hg.start,mul_zero,zero_smul,add_zero]
  have h₁' : P (b-a) = Q + α • D := by simp [P,rampPath,hg.stop]
  simp only [reference,hp',h₀,h₁',Prod.fst_add,Prod.smul_fst,map_add,map_smul] at hw
  rw [mul_add (b-a) ((b-a)⁻¹),mul_inv_cancel₀ ht.ne'] at hw
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  refine hw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hd'.trans (mul_le_mul_of_nonneg_left (add_le_add (h₂.trans q.mass) le_rfl)
      (by norm_num))) ht.le)) (Real.exp_pos _).le)

end Bounded
end SingleControl.UniformReturn
