module
public import SingleControl.ConePicard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Geometric convergence of the lagged iterates -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

variable {u : ℕ → V Ω T} {Z : ℕ → ℝ → H Ω}

private theorem dist_step {z d P C : ℝ} (hd : 0 < d) (hp : 0 ≤ P) (n : ℕ)
    (h : d * z^2 ≤ P * (1/2:ℝ)^(2*n) * Real.exp (2*C*T)) :
    z ≤ √(P * Real.exp (2*C*T) / d) * (1/2:ℝ)^n := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀' hd,
    ← pow_mul, Nat.mul_comm n 2]
  exact h.trans_eq (by ring)

theorem Picard.cauchy (p : Picard l ν x B F u Z)
    (h : Domain Ω Γ) (hT : 0 ≤ T) (hν : 0 < ν) (hB : Bounded B M) :
    CauchySeq u := by
  let d := δ h ν
  have hd := δ_pos h hν
  obtain ⟨P,hP,hp⟩ := p.bounded h hT hν hB
  let E := Real.exp (4*K^2/ν * P)
  let C := growth d E M
  have hc : 0 ≤ C := by unfold C growth d E; positivity
  let q := fun n => cost d (u (n+1)) (u n) (Z (n+1)) (Z n)
  have h₀ (t) (ht : t ∈ Icc 0 T) : q 0 t ≤ P := by
    unfold q
    rw [p.first,p.start]
    exact (hp _).2 t ht
  have hq (n) : ContinuousOn (q (n+1)) (Icc 0 T) :=
    cost_continuous d _ _ (p.step (n+1)).continuous (p.step n).continuous hT
  have hb (n : ℕ) (t) (ht : t ∈ Icc 0 T) :
      q (n+1) t ≤ q n t / 8 + C * ∫ r in (0:ℝ)..t, q (n+1) r := by
    have hE : Real.exp (4*K^2/ν * ‖u (n+1)‖^2) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hp _).1 (by positivity))
    have h' := (p.step (n+1)).recurrence (p.step n) h hν hB hE (Z (n+1)) (Z n) t ht
    have h₁ : ‖(0 : H Ω)‖ = 0 := norm_zero
    have h₂ : ‖(0 : Load Ω T)‖ = 0 := norm_zero
    rw [sub_self,sub_self,h₁,h₂,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,add_zero,mul_zero,zero_add] at h'
    exact h'
  apply cauchySeq_of_le_geometric (1/2) (√(P * Real.exp (2*C*T) / d)) (by norm_num)
  intro n
  rw [dist_comm,dist_eq_norm]
  exact dist_step hd hP n ((cost_full d (u (n+1)) (u n) (Z (n+1)) (Z n) hT).trans
    (contracting_steps hq h₀ hP hc hb n T ⟨hT,le_rfl⟩))

end SingleControl.Cone.Rough
