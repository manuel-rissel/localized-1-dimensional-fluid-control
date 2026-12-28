module
public import SingleControl.ConeLipschitz

/-! # Input maps into the dual force space -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 420000

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

def affine (A : E →L[ℝ] J) (p : J) (v : E) := p + A v

theorem affine_estimate (A : E →L[ℝ] J) (p : J) (v : E) :
    ‖affine A p v‖ ≤ ‖p‖ + ‖A‖ * ‖v‖ :=
  (norm_add_le _ _).trans (add_le_add le_rfl (A.le_opNorm v))

theorem affine_distance (A : E →L[ℝ] J) (p : J) (v w : E) :
    ‖affine A p v - affine A p w‖ ≤ ‖A‖ * ‖v-w‖ := by
  simp only [affine,add_sub_add_left_eq_sub,← map_sub]
  exact A.le_opNorm _

end

variable {Ω Γ : Set Plane} {K ν T : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def source (A : Lp E 2 (time T) →L[ℝ] Load Ω T)
    (f : Lp (H Ω) 2 (time T)) (g : Lp E 2 (time T)) : Load Ω T :=
  body Ω T f + A g

end

section
variable {l : VelocityInterpolation Ω K} {x : H Ω} {w : V Ω T}
  {U : ℝ → H Ω} {B : V Ω T →L[ℝ] Load Ω T}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Lp E 2 (time T) →L[ℝ] Load Ω T} {f : Lp (H Ω) 2 (time T)}
  {g : Lp E 2 (time T)}

theorem Path.source_equation (a : Path l ν x w (source A f g + B w) U)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : X Ω) :
    ⟪val Ω z,U t⟫_ℝ = ⟪val Ω z,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS l ν f w r z + A g r z + B w r z := by
  refine (a.equation t ht z).trans (congrArg (⟪val Ω z,x⟫_ℝ + ·) (interval_congr ?_ ht))
  filter_upwards [body_eq f,Lp.coeFn_add (body Ω T f) (A g),
    Lp.coeFn_add (source A f g) (B w)] with r hb hs ha
  simp only [rhs,Pi.add_apply,ha]
  simp only [source,Pi.add_apply,hs,hb,add_apply,velocityRHS_apply,Pi.zero_apply,inner_zero_right]
  change _ + (⟪val Ω z,f r⟫_ℝ + _ + _) = _
  abel

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem source_estimate (A : Lp E 2 (time T) →L[ℝ] Load Ω T)
    (f : Lp (H Ω) 2 (time T)) (g : Lp E 2 (time T)) :
    ‖source A f g‖ ≤ ‖body Ω T f‖ + ‖A‖ * ‖g‖ :=
  affine_estimate A (body Ω T f) g

theorem source_distance (A : Lp E 2 (time T) →L[ℝ] Load Ω T)
    (f : Lp (H Ω) 2 (time T)) (g g' : Lp E 2 (time T)) :
    ‖source A f g - source A f g'‖ ≤ ‖A‖ * ‖g-g'‖ :=
  affine_distance A (body Ω T f) g g'

/-- Local Lipschitz continuity for wall signals. Only the reference
signal is required to belong to the fixed ball. -/
theorem input_stability (h : Domain Ω Γ) (hT : 0 ≤ T) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (x : H Ω) (M R : ℝ)
    (A : Lp E 2 (time T) →L[ℝ] Load Ω T) (f : Lp (H Ω) 2 (time T)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ B : V Ω T →L[ℝ] Load Ω T, Bounded B M →
      ∀ g g' : Lp E 2 (time T), ‖g'‖ ≤ R →
      ∀ (w v : V Ω T) (U W : ℝ → H Ω), Path l ν x w (source A f g+B w) U →
        Path l ν x v (source A f g'+B v) W → ∀ t ∈ Icc 0 T,
          ‖U t-W t‖ + ‖w-v‖ ≤ C * ‖g-g'‖ := by
  let S := ‖body Ω T f‖ + ‖A‖ * R
  refine (stability h hT hν l x M S).elim ?_
  intro C hC
  have h₀ := hC.1
  refine ⟨C*‖A‖+1,add_pos_of_nonneg_of_pos (mul_nonneg h₀.le (norm_nonneg _)) one_pos,?_⟩
  intro B hB g g' hg w v U W a b t ht
  have hs : ‖source A f g'‖ ≤ S := (source_estimate A f g').trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))
  refine (hC.2 B hB (source A f g) (source A f g') hs w v U W a b t ht).trans ?_
  refine (mul_le_mul_of_nonneg_left (source_distance A f g g') h₀.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
end SingleControl.Cone.Rough
