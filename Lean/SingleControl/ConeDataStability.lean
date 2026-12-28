module
public import SingleControl.ConeDataEstimate

/-! # Uniform continuity estimates on bounded physical data -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 700000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

open Planar.ArcControl
variable {c : Arcs Ω Γ} {h : Domain Ω Γ} {f : Lp (H Ω) 2 (time T)} {g g' : Lp (H1 Ω) 2 (time T)}
variable {Z : ℝ → H Ω} {L : ℝ → Scalar Ω →L[ℝ] H Ω}
  {ψ : Plane → ℝ} {z : X Ω}
variable {Z' : ℝ → H Ω} {L' : ℝ → Scalar Ω →L[ℝ] H Ω}
  {B' : V Ω T →L[ℝ] Load Ω T} {d : Lp ℝ 2 (time T)}
variable {f' : Lp (H Ω) 2 (time T)}

private theorem zero_norm_space (E : Type) [NormedAddCommGroup E] : ‖(0:E)‖ = 0 := norm_zero

theorem Solution.reference (b : Solution l ν y Z' f' g' v W)
    (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (hz : Velocity T M Z') (hM : 0 ≤ M) :
    δ h ν * ‖v‖^2 ≤ Real.exp (2/δ h ν*(M*‖curl Ω‖)^2*T) *
      (‖y‖^2 + 2/δ h ν*‖source (wallMap Ω T ν) f' g'‖^2) := by
  refine b.2.elim ?_
  intro L hl
  refine hl.elim ?_
  intro B hb
  have hs : Solves l ν y B (source (wallMap Ω T ν) f' g') v := ⟨W,hb.2.2⟩
  have he := hs.bound (solves_zero l ν B) h hT hν (hb.2.1.bounded hb.1 hz hM)
  have h₀ : ‖(0 : V Ω T)‖ = 0 := zero_norm_space (V Ω T)
  simp only [sub_zero,h₀,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at he
  exact he

theorem bounded_reference (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (l : VelocityInterpolation Ω K) (M R : ℝ) (hM : 0 ≤ M) :
    ∃ P : ℝ, ∀ {y : H Ω} {Z : ℝ → H Ω} {f : Lp (H Ω) 2 (time T)}
      {g : Lp (H1 Ω) 2 (time T)} {v : V Ω T} {W : ℝ → H Ω},
      Solution l ν y Z f g v W → Velocity T M Z →
      ‖y‖ ≤ R → ‖f‖ ≤ R → ‖g‖ ≤ R → ‖v‖ ≤ P := by
  refine (physical_distance Ω T ν).elim ?_
  intro r hr
  refine hr.elim ?_
  intro s hs
  let S := r * R + s * R
  let A := Real.exp (2/δ h ν*(M*‖curl Ω‖)^2*T)
  refine ⟨√(A * (R^2 + 2/δ h ν*S^2)/δ h ν),?_⟩
  intro y Z f g v W b hz hy hf hg
  have hδ := δ_pos h hν
  have hS : ‖source (wallMap Ω T ν) f g‖ ≤ S := by
    exact (hs.2.2.2 f g).trans (add_le_add (mul_le_mul_of_nonneg_left hf hs.1)
      (mul_le_mul_of_nonneg_left hg hs.2.1))
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀' hδ]
  exact (b.reference h hν hT hz hM).trans
    (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg y) hy 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg (source (wallMap Ω T ν) f g)) hS 2)
        (by positivity))) (Real.exp_pos _).le)

/-- The estimate with the four data errors in Lemma A.4, estimate (A.22). The third
input norm is the dual quotient norm expressed via Riesz representatives,
and the last is the L² norm of a spatial-supremum majorant. -/
theorem data_stability (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (l : VelocityInterpolation Ω K) (M R : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {x y : H Ω} {Z Z' : ℝ → H Ω} {f f' : Lp (H Ω) 2 (time T)}
      {g g' : Lp (H1 Ω) 2 (time T)} {w v : V Ω T} {U W : ℝ → H Ω}
      {d : Lp ℝ 2 (time T)}, Solution l ν x Z f g w U →
      Solution l ν y Z' f' g' v W → Velocity T M Z → Velocity T M Z' →
      VelocityDistance Z Z' d → ‖y‖ ≤ R → ‖f'‖ ≤ R → ‖g'‖ ≤ R → ∀ t ∈ Icc 0 T,
      ‖U t-W t‖ + ‖w-v‖ ≤ C * (‖x-y‖ + ‖f-f'‖ + ‖g-g'‖ + ‖d‖) := by
  refine (bounded_reference h hν hT l M R hM).elim ?_
  intro P hp
  refine (stability_on_paths h hν l T M P hM).elim ?_
  intro C hC
  refine ⟨C,hC.1,?_⟩
  intro x y Z Z' f f' g g' w v U W d a b hz hz' hd hy hf hg
  exact hC.2 a b hz hd (hp b hz' hy hf hg)
end SingleControl.Cone.Rough
