module
public import SingleControl.InjectWall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Trace amplitude and scaling of the injection heat solution -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 300000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

variable {a b : ℝ → ℝ} {u : Plane → ℝ} {r : ℝ}

structure Scaled (L : Lift Ω u) (K r : ℝ) : Prop where
  nn : 0 ≤ K
  value : ‖L.q‖^2 ≤ K*r
  gradient : ‖L.D‖^2 ≤ K/r
  divergence : ‖L.V‖^2 ≤ K*r^3

structure Pulse (r B : ℝ) (a b : ℝ → ℝ) : Prop extends Amplitude (r^2) a b where
  nn : 0 ≤ B
  value : ∀ t ∈ Icc 0 (r^2), |a t| ≤ B/r
  derivative : ∀ t ∈ Icc 0 (r^2), |b t| ≤ B/r^3

theorem add_bound {Y : Type*} [NormedAddCommGroup Y] {x y : Y}
    (hx : ‖x‖^2 ≤ A) (hy : ‖y‖^2 ≤ B) : ‖x+y‖^2 ≤ 2*(A+B) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
    (by nlinarith only [sq_nonneg (‖x‖-‖y‖),hx,hy])

theorem smul_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Y} {α : ℝ} (hα : |α| ≤ A) (hx : ‖x‖^2 ≤ B) :
    ‖α • x‖^2 ≤ A^2*B := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hα 2) hx (sq_nonneg _) (sq_nonneg _)

theorem rate (hr : 0 < r) (K B : ℝ) :
    r^2 * (2*((B/r^3)^2*(K*r^3) + (B/r)^2*(K/r))) = 4*B^2*K/r := by field_simp; ring

theorem work_bound (hS : 0 ≤ S) (hj : MemLp J 2 τ)
    (h : ∀ t ∈ Icc 0 S, ‖J t‖^2 ≤ K) : work S J ≤ S*K := by
  have he := integral_mono_ae (hj.integrable_norm_pow (p := 2) (by norm_num))
    (integrable_const K) (ae_restrict_of_forall_mem measurableSet_Icc h)
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hS,smul_eq_mul] at he
  exact he

variable {L : Lift Ω u}

theorem lift_bounds (hr : 0 < r) (hL : Scaled L K r) (h : Pulse r B a b) :
    work (r^2) (L.force a b) ≤ 4*B^2*K/r ∧
    work (r^2) (fun t => a t • L.D) ≤ B^2*K/r ∧
    ∀ t ∈ Icc 0 (r^2), ‖a t • L.q‖^2 ≤ B^2*K/r := by
  refine ⟨?_,?_,fun t ht => (smul_bound (h.value t ht) hL.value).trans_eq (by field_simp)⟩
  · rw [← rate hr]
    refine work_bound (sq_nonneg _) (L.mem h.toAmplitude) (fun t ht => ?_)
    rw [Lift.force,sub_eq_add_neg]
    exact add_bound (smul_bound (h.derivative t ht) hL.divergence)
      (by rw [norm_neg]; exact smul_bound (h.value t ht) hL.gradient)
  · refine (work_bound (sq_nonneg _) (L.grad_mem h.toAmplitude) (K := (B/r)^2*(K/r))
      (fun t ht => smul_bound (h.value t ht) hL.gradient)).trans_eq ?_
    field_simp

theorem heat_profile (dom : Domain Ω Γ) (hr : 0 < r) (hL : Scaled L K r) (h : Pulse r B a b) :
    ∃ (P : ℝ → Scalar Ω) (G : ℝ → H Ω), WallPath 1 (r^2) 0 P G (fun t x => a t*u x) ∧ P 0 = 0 ∧
    (∀ t ∈ Icc 0 (r^2), ‖P t‖^2 ≤ 10*B^2*K/r) ∧ work (r^2) G ≤ 10*B^2*K/r := by
  have hs : 0 < r^2 := by positivity
  obtain ⟨p⟩ := dom.heat (by norm_num : (0:ℝ) < 1) hs 0 _ (L.mem h.toAmplitude)
  obtain ⟨hj,hd,hq⟩ := lift_bounds hr hL h
  obtain ⟨hp,hg⟩ := heat_control p (L.mem h.toAmplitude) hs (by
    simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using hj :
    ‖(0 : Scalar Ω)‖^2 + work (r^2) (L.force a b) ≤ 4*B^2*K/r)
  refine ⟨_,_,L.solution h.toAmplitude p,by simp [h.start,p.initial],?_,?_⟩
  · intro t ht
    exact (add_bound (hq t ht) (hp t ht)).trans_eq (by ring)
  · have hc : Cost (r^2) (fun t => a t • L.D) (B^2*K/r) :=
      ⟨L.grad_mem h.toAmplitude,hd⟩
    exact (hc.add (show Cost (r^2) p.G _ from ⟨p.dissipation,hg⟩)).2.trans_eq (by ring)

end SingleControl.Injection
