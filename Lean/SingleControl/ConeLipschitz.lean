module
public import SingleControl.ConeSolve

/-! # Local Lipschitz continuity up to the terminal time -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 520000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

private theorem scalar {A R r K c g z : ℝ} (hc : 0 < c)
    (hr : 0 ≤ r) (hr' : r ≤ R) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hz : z^2 ≤ Real.exp (A+K*r^2) * (0^2 + c*g^2)) :
    z ≤ √(Real.exp (A+K*R^2) * c) * g := by
  have hh : Real.exp (A+K*r^2) ≤ Real.exp (A+K*R^2) :=
    Real.exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' 2) hK))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hz
  exact hz.trans (mul_le_mul_of_nonneg_right hh (by positivity))

theorem velocity_bound (h : Domain Ω Γ) (hν : 0 < ν)
    (hB : Bounded B M) {P : ℝ} (hp : ‖v‖ ≤ P)
    (a : Path l ν x w (F+B w) U) (b : Path l ν x v (G+B v) W)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖U t-W t‖ ≤ √(Real.exp (2/δ h ν*M^2*T + 4*K^2/ν*P^2)*(2/δ h ν)) * ‖F-G‖ := by
  have hδ := δ_pos h hν
  have h₁ := (cost_floor hδ w v U W ht.1).trans (a.compare b h hν hB t ht)
  have hz : ‖(0 : H Ω)‖ = 0 := norm_zero
  rw [sub_self,hz] at h₁
  exact scalar (z := ‖U t-W t‖) (g := ‖F-G‖) (A := 2/δ h ν*M^2*T) (K := 4*K^2/ν) (c := 2/δ h ν)
    (by positivity) (norm_nonneg v) hp (by positivity) (norm_nonneg (F-G)) h₁

theorem stability (h : Domain Ω Γ) (hT : 0 ≤ T) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (x : H Ω) (M R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ B : V Ω T →L[ℝ] Load Ω T, Bounded B M →
      ∀ F G : Load Ω T, ‖G‖ ≤ R →
      ∀ (w v : V Ω T) (U W : ℝ → H Ω), Path l ν x w (F+B w) U →
        Path l ν x v (G+B v) W → ∀ t ∈ Icc 0 T,
          ‖U t - W t‖ + ‖w-v‖ ≤ C * ‖F-G‖ := by
  refine (constants h hT hν l x M R).elim ?_
  intro P hP
  refine hP.elim ?_
  intro L hhL
  have hL := hhL.2.1
  let A := Real.exp (2/δ h ν*M^2*T + 4*K^2/ν * P^2)
  have hδ := δ_pos h hν
  have hA : 0 < A := Real.exp_pos _
  have hC : 0 < √(A*(2/δ h ν)) := by positivity
  refine ⟨√(A*(2/δ h ν)) + L,add_pos hC hL,?_⟩
  intro B hB F G hG w v U W a b t ht
  have hh := hhL.2.2 B hB G hG v (show Solves l ν x B G v from ⟨W,b⟩)
  have hp : ‖v‖ ≤ P := hh.1
  have he : ‖w-v‖ ≤ L * ‖F-G‖ := hh.2.2 F w (show Solves l ν x B F w from ⟨U,a⟩)
  rw [add_mul (√(A*(2/δ h ν))) L]
  exact add_le_add (velocity_bound h hν hB hp a b t ht) he

end SingleControl.Cone.Rough
