module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Two rotations for moving the small vortex

The plane is identified with the complex numbers, with its Euclidean norm.
For any point z sufficiently close to d on the circle of radius a, choose
a second centre q on that circle with |q-d|=|z-d|/2. A half turn about q
followed by a rotation about d takes d to z. Every intermediate centre
remains within distance |z-d| of d.

These geometric statements are independent of the PDE. They bound the
intermediate centers and the disks surrounding them. Identification with
the periodic velocity fields is a separate assertion.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.Geometry
open Set

def turn (q : ℂ) (u : Circle) (z : ℂ) : ℂ := q + (u : ℂ) * (z-q)

@[simp] theorem turn_one (q z : ℂ) : turn q 1 z = z := by simp [turn]
@[simp] theorem turn_center (q : ℂ) (u : Circle) : turn q u q = q := by simp [turn]

theorem norm_turn_sub (q z : ℂ) (u : Circle) :
    ‖turn q u z-q‖ = ‖z-q‖ := by
  simp [turn]

theorem turn_inverse (q z : ℂ) (u : Circle) :
    turn q u⁻¹ (turn q u z) = z := by
  simp [turn]

theorem norm_turn_sub_start (q z : ℂ) (u : Circle) :
    ‖turn q u z-z‖ ≤ 2 * ‖q-z‖ := by
  calc
    ‖turn q u z-z‖ ≤ ‖turn q u z-q‖+‖q-z‖ := by
      simpa only [dist_eq_norm] using dist_triangle (turn q u z) q z
    _ = 2*‖q-z‖ := by rw [norm_turn_sub, norm_sub_rev z q]; ring

/-- Explicit comparison with the maximum norm used for the coordinate
plane in the periodic PDE development. -/
theorem complex_norm_le_two (p : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm p‖ ≤ 2*‖p‖ := by
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.equivRealProdCLM.symm p)
  have h₁ : |p.1| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using norm_fst_le p
  have h₂ : |p.2| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using norm_snd_le p
  simp only [Complex.equivRealProdCLM_symm_apply_re,
    Complex.equivRealProdCLM_symm_apply_im] at h
  exact h.trans (by linarith)

/-- The maximum-norm neighborhoods used in `MovingCompositeAvailable`
lie within the Euclidean neighborhoods covered by the rotation argument. -/
theorem complex_ball_margin {a : ℝ} {d z : ℝ × ℝ}
    (hz : ‖z-d‖ < a/100) :
    ‖Complex.equivRealProdCLM.symm z-Complex.equivRealProdCLM.symm d‖ < a/50 := by
  rw [← map_sub]
  have h := complex_norm_le_two (z-d)
  linarith

/-- Every chord length between zero and a diameter is attained. -/
theorem exists_circle_chord {a r : ℝ} (_ha : 0 < a) (hr : 0 ≤ r)
    (hr' : r ≤ 2*a) (d : ℂ) (hd : ‖d‖ = a) :
    ∃ q : ℂ, ‖q‖ = a ∧ ‖q-d‖ = r := by
  let f : ℝ → ℝ := fun t => ‖(Circle.exp t : ℂ)*d-d‖
  have hf : Continuous f :=
    ((continuous_subtype_val.comp Circle.exp.continuous).mul continuous_const).sub
      continuous_const |>.norm
  have h₀ : f 0 = 0 := by simp [f]
  have hπ : f Real.pi = 2*a := by
    simp only [f, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
    rw [show -d-d = (-(2:ℂ))*d by ring, norm_mul, norm_neg, hd]
    norm_num
  have hrange : r ∈ Icc (f 0) (f Real.pi) := by
    rw [h₀,hπ]
    exact ⟨hr,hr'⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc Real.pi_pos.le hf.continuousOn hrange
  refine ⟨(Circle.exp t : ℂ)*d, ?_, ht⟩
  simp [hd]

/-- Equal radii determine a rotation, including the zero-radius case. -/
theorem exists_turn {q z w : ℂ} (h : ‖z-q‖ = ‖w-q‖) :
    ∃ u : Circle, turn q u z = w := by
  by_cases hz : z-q = 0
  · have hw : w-q = 0 := norm_eq_zero.mp (by rw [← h,hz,norm_zero])
    refine ⟨1, ?_⟩
    simp [sub_eq_zero.mp hz,sub_eq_zero.mp hw]
  · let u : Circle := ⟨(w-q)/(z-q), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div,← h,div_self (norm_ne_zero_iff.mpr hz)]⟩
    refine ⟨u,?_⟩
    change q+((w-q)/(z-q))*(z-q) = w
    rw [div_mul_cancel₀ _ hz]
    abel

/-- The two-rotation construction, with bounds on all intermediate centers. -/
theorem two_turns {a : ℝ} (ha : 0 < a) {d z : ℂ} (hd : ‖d‖ = a)
    (hz : ‖z-d‖ < a/50) :
    ∃ q : ℂ, ∃ u : Circle,
      ‖q‖ = a ∧ ‖q-d‖ = ‖z-d‖/2 ∧
      turn d u (turn q (-1) d) = z ∧
      (∀ v : Circle, ‖turn q v d-d‖ ≤ ‖z-d‖) ∧
      (∀ v : Circle, ‖turn d v (turn q (-1) d)-d‖ = ‖z-d‖) := by
  obtain ⟨q,hq,hqd⟩ := exists_circle_chord ha
    (by positivity : 0 ≤ ‖z-d‖/2) (by linarith) d hd
  have he : turn q (-1) d-d = 2*(q-d) := by
    simp only [turn, Circle.coe_neg, Circle.coe_one]
    ring
  have hn : ‖turn q (-1) d-d‖ = ‖z-d‖ := by
    rw [he,norm_mul,hqd]
    norm_num
    ring
  obtain ⟨u,hu⟩ := exists_turn hn
  refine ⟨q,u,hq,hqd,hu,?_,?_⟩
  · intro v
    calc
      ‖turn q v d-d‖ ≤ 2*‖q-d‖ := norm_turn_sub_start q d v
      _ = ‖z-d‖ := by rw [hqd]; ring
  · intro v
    rw [norm_turn_sub,hn]

/-- A point within a moving small disk remains within the rigid core of
any neighbouring rotation centre. -/
theorem rigid_core_margin {a : ℝ} (ha : 0 < a) {d q z x : ℂ}
    (hq : ‖q-d‖ < a/50) (hz : ‖z-d‖ < a/50)
    (hx : ‖x-z‖ ≤ a/1000) : ‖x-q‖ < a/20 := by
  have h₁ : ‖x-q‖ ≤ ‖x-z‖+‖z-q‖ := by
    simpa only [dist_eq_norm] using dist_triangle x z q
  have h₂ : ‖z-q‖ ≤ ‖z-d‖+‖q-d‖ := by
    simpa only [dist_eq_norm,norm_sub_rev d q] using dist_triangle z d q
  linarith

/-- The two centres of a concentrating lens lie in the admissible disk
around the radial projection of its midpoint. -/
theorem lens_margin {a : ℝ} (ha : 0 < a) {d y v : ℂ}
    (hy : ‖y-d‖ < a/200) (hv : ‖v‖ < a/1000) :
    ‖(y+v)-d‖ < a/100 ∧ ‖(y-v)-d‖ < a/100 := by
  have hp : ‖(y+v)-d‖ ≤ ‖y-d‖+‖v‖ := by
    rw [show (y+v)-d = (y-d)+v by ring]
    exact norm_add_le _ _
  have hm : ‖(y-v)-d‖ ≤ ‖y-d‖+‖v‖ := by
    rw [show (y-v)-d = (y-d)-v by ring]
    exact norm_sub_le _ _
  constructor <;> linarith

end ControlFoundations.Geometry
