module
public import SingleControl.InjectQuadratic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Contraction on a ball of square-integrable loads -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

theorem ball_fixed {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
    (f : Y → Y) (hm : ∀ x, ‖x‖ ≤ 1 → ‖f x‖^2 ≤ 1)
    (hd : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖f x-f y‖^2 ≤ 1/4 * ‖x-y‖^2) :
    ∃ x, ‖x‖ ≤ 1 ∧ f x = x := by
  let D := Metric.closedBall (0:Y) 1
  have hh (x : Y) : x ∈ D ↔ ‖x‖ ≤ 1 := by simp [D]
  have : IsClosed D := Metric.isClosed_closedBall
  have : CompleteSpace D := IsClosed.completeSpace_coe
  have : Nonempty D := ⟨⟨0,(hh _).mpr (by simp)⟩⟩
  let g : D → D := fun x => ⟨f x.val,(hh _).mpr (le_of_sq_le_sq
    ((hm x.val ((hh _).mp x.property)).trans_eq (one_pow 2).symm) zero_le_one)⟩
  have hg : ContractingWith ⟨1 / 2, by norm_num⟩ g := by
    refine ⟨show (1:ℝ)/2 < 1 by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x.val) (f y.val) ≤ 1/2 * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,show ((1:ℝ)/2)^2 = 1/4 by norm_num]
    exact hd _ _ ((hh _).mp x.property) ((hh _).mp y.property)
  exact ⟨_,(hh _).mp (hg.fixedPoint g).property,congrArg Subtype.val hg.fixedPoint_isFixedPt.eq⟩

abbrev Flux (Ω : Set Plane) (S : ℝ) :=
  Lp (H Ω) 2 (volume.restrict (Icc (0:ℝ) S))

theorem flux_norm (g : Flux Ω S) : work S (⇑g) = ‖g‖^2 :=
  (Lp.norm_sq_eq_integral_norm_sq g).symm

theorem flux_distance (g h : Flux Ω S) : work S (⇑g-⇑h) = ‖g-h‖^2 := by
  rw [← flux_norm]
  exact integral_congr_ae ((Lp.coeFn_sub g h).symm.mono (fun _ he => by simp only [he]))

theorem response_bounds (dom : Domain Ω Γ) (hS : 0 < S) (hx : ‖x‖ ≤ 1)
    (g : Flux Ω S) (hg : ‖g‖ ≤ 1) (p : HeatPath 1 S x (⇑g)) :
    Bounded dom S (factor dom * 2) p.z ∧ Mixed S (lengthFactor S * 2) p.z := by
  have he : ‖x‖^2 + work S (⇑g) ≤ 2 := by
    rw [flux_norm]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2,pow_le_pow_left₀ (norm_nonneg _) hg 2]
  exact ⟨heat_bounded dom p (Lp.memLp g) hS he,heat_mixed p (Lp.memLp g) hS he⟩

theorem response_difference (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hS : 0 < S)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : Bounded dom S A P) (hp : Mixed S B P)
    (hx : ‖x‖ ≤ 1) (g h : Flux Ω S) (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (p : HeatPath 1 S x (⇑g)) (q : HeatPath 1 S x (⇑h)) :
    Cost S (rhs dom P p.z F - rhs dom P q.z F) (budget dom K S A B * ‖g-h‖^2) := by
  let r := difference p q (Lp.memLp g) (Lp.memLp h)
  have hr := (Lp.memLp g).sub (Lp.memLp h)
  have he : ‖(0 : Scalar Ω)‖^2 + work S (⇑g-⇑h) ≤ ‖g-h‖^2 := by simp [flux_distance]
  obtain ⟨hw,hw'⟩ := response_bounds dom hS hx h hh q
  exact difference_cost dom l ha hb (sq_nonneg _) hu hp hw hw'
    (response_bounds dom hS hx g hg p).2 (heat_bounded dom r hr hS he) (heat_mixed r hr hS he)

end SingleControl.Injection
