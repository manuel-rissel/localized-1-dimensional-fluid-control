module

public import SingleControl.PulseL2Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Norm of the nonlinear flux involving a packet

The old vorticity is only assumed square integrable. Spatial Hölder
estimates keep the dependence on its norm linear.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Flux
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {A Ω Γ : Set Plane} {ρ C e B M : ℝ} {u : Flow}
  {dom : Domain Ω Γ} {p z : Scalar Ω} {Y : H Ω}

def extra (dom : Domain Ω Γ) (p z : Scalar Ω) (Y : H Ω) : H Ω :=
  term p (Y + recover dom p) + term p (recover dom z)

def residual (dom : Domain Ω Γ) (p z : Scalar Ω) (Y : H Ω) : H Ω :=
  term z (recover dom p) + extra dom p z Y

structure Valid (dom : Domain Ω Γ) (p z : Scalar Ω) (Y : H Ω) : Prop where
  old : Product z (recover dom p)
  wall : Product p (Y + recover dom p)
  nonlinear : Product p (recover dom z)

theorem Valid.pointwise (h : Valid dom p z Y) :
    ⇑(residual dom p z Y) =ᵐ[volume.restrict Ω] fun x =>
      z x • recover dom p x + p x • (Y x + recover dom (z+p) x) := by
  filter_upwards [h.old.ae,h.wall.ae,h.nonlinear.ae,Lp.coeFn_add Y (recover dom p),
    Lp.coeFn_add (recover dom z) (recover dom p),Lp.coeFn_add (term z (recover dom p))
    (extra dom p z Y),Lp.coeFn_add (term p (Y+recover dom p)) (term p (recover dom z))]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  unfold residual
  rw [h₆,Pi.add_apply,extra,h₇,Pi.add_apply,h₁,h₂,h₃,h₄,Pi.add_apply,map_add,h₅,Pi.add_apply]
  rw [← smul_add,add_right_comm,add_assoc]

lemma size_fourth (dom : Domain Ω Γ) (hp : IntegrableOn (fun x => |p x|^4) Ω) :
    ‖p‖ ≤ √√(volume.real Ω) * √√(∫ x in Ω, |p x|^4) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hq : MemLp (fun x => |p x|^2) 2 (volume.restrict Ω) := by
    refine (memLp_two_iff_integrable_sq (by simpa only [Real.norm_eq_abs] using!
      ((Lp.aestronglyMeasurable p).norm.pow 2))).mpr ?_
    simpa only [← pow_mul] using! hp
  have he : (∫ x in Ω, p x ^ 2) ≤ √(volume.real Ω) * √(∫ x in Ω, |p x|^4) := by
    have h := cauchy_abs (memLp_const (μ := volume.restrict Ω) (p := 2) (1:ℝ)) hq
    have h4 (x : ℝ) : |x|^4 = x^4 := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]
    simpa only [← pow_mul,abs_pow,abs_abs,sq_abs,h4,abs_one,one_mul,one_pow,setIntegral_const,
      smul_eq_mul,mul_one] using! h
  rw [← sqrt_sq (norm_nonneg _),Lp.norm_sq_eq_integral_sq,← sqrt_mul (sqrt_nonneg _)]
  exact sqrt_le_sqrt he

def constant (Ω : Set Plane) (B C M : ℝ) := (M+C)*√√(volume.real Ω) + √B

theorem spatial (hp : PhysicalBounds dom ρ C p)
    (h4 : IntegrableOn (fun x => |p x|^4) Ω) (hB : 0 ≤ B)
    (hb : IntegrableOn (fun x => ‖recover dom z x‖^4) Ω ∧
      √(∫ x in Ω, ‖recover dom z x‖^4) ≤ B * ‖z‖^2)
    (hM : 0 ≤ M) (hy : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ M) :
    Valid dom p z Y ∧ ‖term z (recover dom p)‖ ≤ C * ‖z‖ ∧
    ‖extra dom p z Y‖ ≤ constant Ω B C M * (1+‖z‖) * √√(∫ x in Ω, |p x|^4) := by
  have hC := hp.nn
  obtain ⟨ho,h₁⟩ := bounded z hC hp.speed
  have hu : ∀ᵐ x ∂volume.restrict Ω, ‖(Y+recover dom p) x‖ ≤ M+C := by
    filter_upwards [hy,hp.speed,Lp.coeFn_add Y (recover dom p)] with x hx hp' he
    rw [he,Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add hx hp')
  obtain ⟨hw,h₂⟩ := bounded p (by positivity) hu
  obtain ⟨hn,h₃⟩ := fourth_product h4 hb.1
  let Q := √√(∫ x in Ω, |p x|^4)
  have hq : 0 ≤ Q := sqrt_nonneg _
  have h₄ : ‖term p (recover dom z)‖ ≤ Q*(√B*‖z‖) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine (sqrt_le_sqrt (h₃.trans (mul_le_mul_of_nonneg_left hb.2 (sqrt_nonneg _)))).trans_eq ?_
    rw [sqrt_mul (sqrt_nonneg _),sqrt_mul hB,sqrt_sq (norm_nonneg _)]
  refine ⟨⟨ho,hw,hn⟩,h₁,(norm_add_le _ _).trans ((add_le_add (h₂.trans
    (mul_le_mul_of_nonneg_left (size_fourth dom h4) (by positivity))) h₄).trans ?_)⟩
  let R := (M+C)*√√(volume.real Ω)
  have hr : 0 ≤ R := by unfold R; positivity
  calc
    _ = (R+√B*‖z‖)*Q := by unfold R Q; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hq
      change R+√B*‖z‖ ≤ (R+√B)*(1+‖z‖)
      nlinarith [mul_nonneg hr (norm_nonneg z),sqrt_nonneg B]

end SingleControl.Pulse.Cartesian.Flux
