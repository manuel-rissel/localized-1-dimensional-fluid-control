module

public import SingleControl.PulseBaseCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform variation of the background rate
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {T M K h γ β C : ℝ}
  {B : V Ω T →L[ℝ] Load Ω T} {R : ι → ℝ → H Ω} {u : V Ω T}
  {l : VelocityInterpolation Ω K} {F : Load Ω T} {U : ℝ → H Ω}
  {d : ι → H Ω} {S : ι → ℝ} {dom : Domain Ω Γ}

private theorem cost_integral {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {a b : ℝ} {g : ℝ → G} (f : Lp E 2 (time T)) (hg : MemLp g 2 (time T))
    (hT : 0 ≤ T) {r : ℝ → ℝ} (hi : Integrable r (time T))
    (he : ∀ᵐ t ∂time T, ‖r t‖ ≤ a*(1+‖g t‖^2+‖f t‖^2)*b) :
    (∫ t, ‖r t‖ ∂time T) ≤ a*(T+(∫ t in Ioc 0 T, ‖g t‖^2)+‖f‖^2)*b := by
  have hf : Integrable (fun t => ‖f t‖^2) (time T) := (Lp.memLp f).integrable_norm_pow (by norm_num)
  have hj : Integrable (fun t => ‖g t‖^2) (time T) := hg.integrable_norm_pow (by norm_num)
  have ho : Integrable (fun _ => (1 : ℝ)) (time T) := integrable_const _
  have hh : Integrable (fun t => 1+‖g t‖^2) (time T) := ho.add hj
  have hx : Integrable (fun t => 1+‖g t‖^2+‖f t‖^2) (time T) := hh.add hf
  have hv := integral_mono_ae hi.norm ((hx.const_mul a).mul_const b) he
  have ho' : (∫ _t, (1 : ℝ) ∂time T) = T := by
    change (∫ _t in Icc (0:ℝ) T, (1 : ℝ)) = _
    rw [setIntegral_const,volume_real_Icc,sub_zero,max_eq_left hT,smul_eq_mul,mul_one]
  rw [integral_mul_const,integral_const_mul,integral_add hh hf,integral_add ho hj,
    ho'] at hv
  rw [Lp.norm_sq_eq_integral_norm_sq,← integral_Icc_eq_integral_Ioc]
  exact hv

theorem integral_rhs (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (u : V Ω T)
    (F : Load Ω T) (hT : 0 ≤ T) (hm : ∀ᵐ t ∂time T, ‖val Ω (u t)‖ ≤ M)
    (hd : MemLp (rhs l 1 u F) 2 (time T)) (w : Scalar Ω) :
    IntegrableOn (fun t => rhs l 1 u F t (reconstruction dom.curl_bijective w)) (Icc 0 T) ∧
    (∫ t in Icc 0 T, ‖rhs l 1 u F t (reconstruction dom.curl_bijective w)‖) ≤
      rateCost dom K M * (T+‖(curl Ω).compLpL 2 (time T) u‖^2+‖F‖^2)*‖w‖ := by
  have hi := (eval_memLp (reconstruction dom.curl_bijective w) hd).integrable (by norm_num)
  refine ⟨hi,?_⟩
  rw [← Kinetic.curl_integral]
  exact cost_integral F ((curl Ω).comp_memLp' (Lp.memLp u)) hT hi
    (hm.mono (fun t ht => rhs_abs_bound dom l u F w t ht))

theorem turned (z : X Ω) : turnField Ω (testGradient z) = val Ω z := by
  apply Lp.ext
  rw [testGradient,map_neg]
  filter_upwards [Lp.coeFn_neg (turnField Ω (turnField Ω (val Ω z))),
    turnField_ae (turnField Ω (val Ω z)),turnField_ae (val Ω z)] with x hx hu hv
  rw [hx,Pi.neg_apply,hu,hv]
  ext i
  fin_cases i <;> simp

end SingleControl.Pulse.Cartesian
