module
public import SingleControl.ConeRough

/-! # Differences of space-time transport operators -/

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

/-- An L²-in-time majorant for the spatial essential supremum of the
velocity difference. No measurability in the L∞ norm is imposed. -/
def VelocityDistance (Z Z' : ℝ → H Ω) (d : Lp ℝ 2 (time T)) : Prop :=
  ∀ᵐ t ∂time T, ∀ᵐ y ∂volume.restrict Ω, ‖Z t y - Z' t y‖ ≤ d t

theorem Multiplies.distance (hl : Multiplies T Z L) (hl' : Multiplies T Z' L')
    (hd : VelocityDistance Z Z' d) :
    ∀ᵐ t ∂time T, ∀ v, ‖L t v - L' t v‖ ≤ d t * ‖v‖ := by
  filter_upwards [hl,hl',hd] with t h₁ h₂ he
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h₁ v,h₂ v,he,Lp.coeFn_sub (L t v) (L' t v)] with y hy hy' h₀ hs
  rw [hs,Pi.sub_apply,hy,hy',← smul_sub,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)

def DriftDistance (B B' : V Ω T →L[ℝ] Load Ω T) (d : Lp ℝ 2 (time T)) : Prop :=
  ∀ v, ∀ᵐ t ∂time T, ∀ z : X Ω,
    |B v t z - B' v t z| ≤ ‖curl Ω‖ * ‖d t‖ * ‖v t‖ * ‖val Ω z‖

theorem Transported.distance (ha : Transported B L) (hb : Transported B' L')
    (hl : Multiplies T Z L) (hl' : Multiplies T Z' L')
    (hd : VelocityDistance Z Z' d) : DriftDistance B B' d := by
  intro v
  filter_upwards [ha v,hb v,hl.distance hl' hd] with t he he' hh
  intro z
  let q := curl Ω (v t)
  have hn : ‖turnField Ω (L t q - L' t q)‖ = ‖L t q - L' t q‖ := by
    have h₀ : ‖turnField Ω (L t q - L' t q)‖ ^ 2 = ‖L t q - L' t q‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,turnField_inner,real_inner_self_eq_norm_sq]
    exact le_antisymm (le_of_sq_le_sq h₀.le (norm_nonneg _))
      (le_of_sq_le_sq h₀.ge (norm_nonneg _))
  rw [he,he',neg_sub_neg,abs_sub_comm,← inner_sub_right,← map_sub (turnField Ω)]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm ‖val Ω z‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine hn.trans_le ((hh _).trans ?_)
  rw [mul_comm ‖curl Ω‖,mul_assoc]
  exact mul_le_mul (le_abs_self _) ((curl Ω).le_opNorm _) (norm_nonneg _) (norm_nonneg _)

theorem drift_power (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (hB : Bounded B M) (hd : DriftDistance B B' d)
    (w v : V Ω T) (F G : Load Ω T) :
    ∀ᵐ t ∂time T,
      2 * (rhs l ν w (F+B w) - rhs l ν v (G+B' v)) t (w t - v t) +
        δ h ν * ‖w t - v t‖^2 ≤
      ((2 / δ h ν) * ‖(F-G) t‖^2 + ‖curl Ω‖^2 * ‖d t‖^2) +
        (2 / δ h ν * M^2 + (4*K^2/ν+1) * ‖v t‖^2) * ‖val Ω (w t - v t)‖^2 := by
  filter_upwards [difference_power h l hν hB w v F G,hd v,
    Lp.coeFn_add G (B v),Lp.coeFn_add G (B' v)] with t hp hb hg hg'
  let z := w t - v t
  have h₀ := (le_abs_self _).trans (hb z)
  have h₁ : 2 * (B v t z - B' v t z) ≤ ‖curl Ω‖^2 * ‖d t‖^2 +
      ‖v t‖^2 * ‖val Ω z‖^2 := by
    refine (mul_le_mul_of_nonneg_left h₀ zero_le_two).trans ?_
    simpa only [mul_pow, mul_assoc] using
      two_mul_le_add_sq (‖curl Ω‖ * ‖d t‖) (‖v t‖ * ‖val Ω z‖)
  unfold z at h₁
  simp only [rhs,Pi.add_apply,Pi.sub_apply,hg,hg',add_apply,sub_apply] at hp ⊢
  linear_combination hp + h₁
end SingleControl.Cone.Rough
