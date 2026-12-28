module
public import SingleControl.ConeVelocityEstimate

/-! # Estimate in terms of the physical data -/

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

private theorem body_distance (f f' : Lp (H Ω) 2 (time T)) :
    ‖body Ω T f - body Ω T f'‖ ≤ ‖body Ω T‖ * ‖f-f'‖ := by
  have hh := (body Ω T).le_opNorm (f-f')
  exact Eq.trans_le (congrArg norm ((body Ω T).map_sub f f').symm) hh


private theorem source_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Lp E 2 (time T) →L[ℝ] Load Ω T) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (∀ (f f' : Lp (H Ω) 2 (time T)) (g g' : Lp E 2 (time T)),
        ‖source A f g - source A f' g'‖ ≤ a * ‖f-f'‖ + b * ‖g-g'‖) ∧
      ∀ (f : Lp (H Ω) 2 (time T)) (g : Lp E 2 (time T)),
        ‖source A f g‖ ≤ a * ‖f‖ + b * ‖g‖ := by
  have he (f : Lp (H Ω) 2 (time T)) (g : Lp E 2 (time T)) :
      ‖source A f g‖ ≤ ‖body Ω T‖ * ‖f‖ + ‖A‖ * ‖g‖ :=
    (source_estimate A f g).trans (add_le_add ((body Ω T).le_opNorm f) le_rfl)
  refine ⟨‖body Ω T‖,‖A‖,norm_nonneg (body Ω T),norm_nonneg A,?_,he⟩
  intro f f' g g'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (source A f' g) _).trans
    (add_le_add ?_ (source_distance A f' g g'))
  unfold source
  rw [add_sub_add_right_eq_sub]
  exact body_distance f f'

theorem physical_distance (Ω : Set Plane) (T ν : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (∀ (f f' : Lp (H Ω) 2 (time T)) (g g' : Lp (H1 Ω) 2 (time T)),
        ‖source (wallMap Ω T ν) f g - source (wallMap Ω T ν) f' g'‖ ≤
          a * ‖f-f'‖ + b * ‖g-g'‖) ∧
      ∀ (f : Lp (H Ω) 2 (time T)) (g : Lp (H1 Ω) 2 (time T)),
        ‖source (wallMap Ω T ν) f g‖ ≤ a * ‖f‖ + b * ‖g‖ :=
  source_pair (E := H1 Ω) (wallMap Ω T ν)

private theorem data_cost {a b z d p A C m D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hm : 0 < m) (he : p ≤ A*b + C*z) :
    a^2 + (2/m*p^2 + D^2*d^2) ≤
      (1 + (2/m*(A+C)^2 + D^2)) * (a + b + z + d)^2 := by
  let S := a + b + z + d
  have h₀ : a ≤ S := by unfold S; linarith
  have h₁ : b ≤ S := by unfold S; linarith
  have h₂ : z ≤ S := by unfold S; linarith
  have h₃ : d ≤ S := by unfold S; linarith
  have h₄ : p ≤ (A+C)*S := he.trans (by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hA) (mul_le_mul_of_nonneg_left h₂ hC))
  rw [add_mul 1,one_mul,add_mul (2/m*(A+C)^2)]
  refine add_le_add (pow_le_pow_left₀ ha h₀ 2)
    (add_le_add ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h₃ 2) (sq_nonneg _)))
  rw [mul_assoc (2/m),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h₄ 2) (by positivity)

private theorem state_cost {u v d E S : ℝ} (hd : 0 < d)
    (hE : 0 ≤ E) (hS : 0 ≤ S) (h : u^2+d*v^2 ≤ E*S^2) :
    u+v ≤ √(2 * (1 + 1/d) * E) * S := by
  have hu : u^2 ≤ E*S^2 := (le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg v))).trans h
  have hv : v^2 ≤ E*S^2 / d :=
    (le_div_iff₀' hd).mpr ((le_add_of_nonneg_left (sq_nonneg u)).trans h)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv] at hv ⊢
  nlinarith only [hu,hv,sq_nonneg (u-v)]

/-- The estimate for two experiments, allowing different prescribed
drifts, initial states, body forces and wall signals. -/
theorem Solution.energy (a : Solution l ν x Z f g w U)
    (b : Solution l ν y Z' f' g' v W) (h : Domain Ω Γ) (hν : 0 < ν)
    (hz : Velocity T M Z) (hM : 0 ≤ M)
    (hd : VelocityDistance Z Z' d) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖U t - W t‖^2 + δ h ν * ‖w-v‖^2 ≤
    2 * Real.exp (2/δ h ν * (M * ‖curl Ω‖)^2*T + (4*K^2/ν+1) * ‖v‖^2) *
      (‖x-y‖^2 + (2/δ h ν *
        ‖source (wallMap Ω T ν) f g - source (wallMap Ω T ν) f' g'‖^2 +
          ‖curl Ω‖^2 * ‖d‖^2)) := by
  refine a.2.elim ?_
  intro L hl
  refine hl.elim ?_
  intro B hb
  refine b.2.elim ?_
  intro L' hl'
  refine hl'.elim ?_
  intro B' hb'
  exact Path.driftCompare (B := B) (B' := B') (F := source (wallMap Ω T ν) f g)
    (G := source (wallMap Ω T ν) f' g') hb.2.2 hb'.2.2 h hν
    (hb.2.1.bounded hb.1 hz hM) (hb.2.1.distance hb'.2.1 hb.1 hb'.1 hd) t ht

theorem stability_on_paths (h : Domain Ω Γ) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (T M P : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {x y : H Ω} {Z Z' : ℝ → H Ω} {f f' : Lp (H Ω) 2 (time T)}
      {g g' : Lp (H1 Ω) 2 (time T)} {w v : V Ω T} {U W : ℝ → H Ω}
      {d : Lp ℝ 2 (time T)}, Solution l ν x Z f g w U →
      Solution l ν y Z' f' g' v W → Velocity T M Z → VelocityDistance Z Z' d →
      ‖v‖ ≤ P → ∀ t ∈ Icc 0 T,
      ‖U t-W t‖ + ‖w-v‖ ≤ C * (‖x-y‖ + ‖f-f'‖ + ‖g-g'‖ + ‖d‖) := by
  refine (physical_distance Ω T ν).elim ?_
  intro r hr
  refine hr.elim ?_
  intro s hs
  let D := δ h ν
  have hD : 0 < D := δ_pos h hν
  let Q := 1 + (2/D*(r+s)^2 + ‖curl Ω‖^2)
  let F (p : ℝ) := 2 * Real.exp (2/D * (M * ‖curl Ω‖)^2*T + (4*K^2/ν+1) * p^2)
  have hQ : 0 < Q := by unfold Q; positivity
  have hF : 0 < F P := by unfold F; positivity
  refine ⟨√(2 * (1 + 1/D) * (F P * Q)),by positivity,?_⟩
  intro x y Z Z' f f' g g' w v U W d a b hz hd hp t ht
  apply state_cost hD (by positivity) (by positivity)
  refine (a.energy b h hν hz hM hd t ht).trans ?_
  rw [mul_assoc (F P) Q]
  have he : F ‖v‖ ≤ F P := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg v) hp 2) (by positivity)))) (by norm_num)
  refine mul_le_mul he ?_ (by unfold D at hD; positivity) hF.le
  exact data_cost (norm_nonneg (x-y)) (norm_nonneg (f-f')) (norm_nonneg (g-g')) (norm_nonneg d)
    (norm_nonneg (source (wallMap Ω T ν) f g - source (wallMap Ω T ν) f' g'))
    hs.1 hs.2.1 hD (hs.2.2.1 f f' g g')
end SingleControl.Cone.Rough
