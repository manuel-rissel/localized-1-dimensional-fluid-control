module
public import SingleControl.ConeRecurrence

/-! # Convergence of Picard iterates for bounded drifts -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

variable {u : ℕ → V Ω T} {Z : ℕ → ℝ → H Ω}

/-- Lag the prescribed linear drift by one iteration. The exact
quadratic nonlinearity is retained at every iteration. -/
structure Picard (l : VelocityInterpolation Ω K) (ν : ℝ) (x : H Ω)
    (B : V Ω T →L[ℝ] Load Ω T) (F : Load Ω T) (u : ℕ → V Ω T)
    (Z : ℕ → ℝ → H Ω) : Prop where
  first : u 0 = 0
  start : Z 0 = 0
  step : ∀ n, Path l ν x (u (n+1)) (F+B (u n)) (Z (n+1))

private theorem zero_norm (E : Type) [NormedAddCommGroup E] : ‖(0:E)‖ = 0 := norm_zero

private theorem cost_zero (d : ℝ) (t : ℝ) :
    cost (Ω := Ω) (T := T) d 0 0 0 0 t = 0 := by
  simp only [cost,Pi.zero_apply,sub_self,zero_norm,zero_pow (by decide : (2:ℕ) ≠ 0),
    intervalIntegral.integral_zero,mul_zero,add_zero]

theorem Picard.bounded (p : Picard l ν x B F u Z)
    (h : Domain Ω Γ) (hT : 0 ≤ T) (hν : 0 < ν) (hB : Bounded B M) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ n, ‖u n‖^2 ≤ P ∧
      ∀ t ∈ Icc 0 T, cost (δ h ν) (u n) 0 (Z n) 0 t ≤ P := by
  let d := δ h ν
  let A := ‖x‖^2 + 1/d * ‖F‖^2
  let C := growth d 1 M
  let q := fun n => cost d (u n) 0 (Z n) 0
  have hd : 0 < d := δ_pos h hν
  have ha : 0 ≤ A := by unfold A; positivity
  have hc : 0 ≤ C := by unfold C growth; positivity
  have h₀ (t : ℝ) (_ : t ∈ Icc 0 T) : q 0 t ≤ 0 := by
    unfold q
    rw [p.first,p.start,cost_zero]
  have hq (n) : ContinuousOn (q (n+1)) (Icc 0 T) :=
    cost_continuous d _ _ (p.step n).continuous continuousOn_const hT
  have hZ : Path (T := T) l ν 0 0 (0+B 0) 0 := by
    rw [B.map_zero,add_zero]
    exact path_zero l ν T
  have he : Real.exp (4*K^2/ν * ‖(0 : V Ω T)‖^2) ≤ 1 := by
    rw [zero_norm (V Ω T),zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,Real.exp_zero]
  have hb (n : ℕ) (t) (ht : t ∈ Icc 0 T) :
      q (n+1) t ≤ A + q n t / 8 + C * ∫ r in (0:ℝ)..t, q (n+1) r := by
    have h' := (p.step n).recurrence hZ h hν hB he (Z n) 0 t ht
    rw [sub_zero,sub_zero,one_mul] at h'
    exact h'
  let P := 4*A*Real.exp (2*C*T)
  have hp : 0 ≤ P := by unfold P; positivity
  have hh (n : ℕ) (t) (ht : t ∈ Icc 0 T) : q n t ≤ P :=
    (bounded_steps hq h₀ ha hc hb n t ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (by positivity))
  refine ⟨P/d+P,by positivity,fun n => ⟨?_,fun t ht =>
    (hh n t ht).trans (le_add_of_nonneg_left (by positivity))⟩⟩
  have h' := (cost_full d (u n) 0 (Z n) 0 hT).trans (hh n T ⟨hT,le_rfl⟩)
  rw [sub_zero] at h'
  exact ((le_div_iff₀' hd).mpr h').trans (le_add_of_nonneg_right hp)

end SingleControl.Cone.Rough
