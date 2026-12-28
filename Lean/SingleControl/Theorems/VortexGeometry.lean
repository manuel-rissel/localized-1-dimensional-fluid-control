module
public import SingleControl.DiskExplicit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The local angular speeds in the explicit three-vortex profile -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Vortex
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Dependency Planar.Interior.Shifts Planar.Interior.TwoDisk
open SingleControl.Interior
open FlowAnalysis.Cutoff

variable {a r : ℝ} {x : Plane}

/-- Strict decrease reaches the cutoff radius itself, where the speed is zero. -/
theorem speed_strict (hr : 0 < r) : StrictAntiOn (bump r) (Icc 0 r) := by
  intro s hs t ht hst
  have hr' : 0 < r^2 := sq_pos_of_pos hr
  have hq : 0 < 1 - s^2/r^2 := sub_pos.mpr ((div_lt_one hr').mpr
    (pow_lt_pow_left₀ (hst.trans_le ht.2) hs.1 (by decide)))
  have hlt : 1 - t^2/r^2 < 1 - s^2/r^2 :=
    sub_lt_sub_left (div_lt_div_of_pos_right
      (pow_lt_pow_left₀ hst hs.1 (by decide)) hr') _
  unfold bump Λ
  rw [ite_eq_left hq]
  split
  · rename_i h
    rw [neg_div,neg_div,Real.exp_lt_exp,neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt h hlt
  · exact Real.exp_pos _

theorem speed_zero (hr : 0 < r) {s : ℝ} (hs : r ≤ s) : bump r s = 0 := by
  have h : 1 ≤ s^2/r^2 := (one_le_div (sq_pos_of_pos hr)).mpr
    (pow_le_pow_left₀ hr.le hs 2)
  exact ite_eq_right (not_lt.mpr (sub_nonpos.mpr h))

/-- The seed is exactly the field obtained from the angular speed in §2. -/
theorem seed_formula (ha : 0 < a) :
    seed a = Z (Profile.p a) (bump (a/1000)) := by
  funext x
  have h : 0 ≤ Profile.sq (x-Profile.p a) := by unfold Profile.sq; positivity
  rw [seed,Profile.atCentre,← sub_eq_add_neg,Profile.spin,Z,bump,Real.sq_sqrt h,
    seedCoefficient_formula (by positivity : 0 < a/1000),theta_formula]
  simp only [J,Λ,Prod.smul_mk,smul_eq_mul,mul_neg,neg_mul]

theorem seed_support (a : ℝ) :
    tsupport (seed a) ⊆ {x | Profile.sq (x-Profile.p a) ≤ (a/1000)^2} := by
  apply closure_minimal
  · intro x hx
    change Profile.sq (x-Profile.p a) ≤ (a/1000)^2
    exact le_of_not_gt fun h => hx (by
      simp [seed,Profile.atCentre,Profile.spin,← sub_eq_add_neg,seedCoefficient_zero h.le])
  · apply isClosed_le _ continuous_const
    unfold Profile.sq
    fun_prop

theorem sq_neg (x : Plane) : Profile.sq (-x) = Profile.sq x := by
  simp [Profile.sq]

theorem disjoint_small (ha : 0 < a) :
    Disjoint {x | Profile.sq (x-Profile.c a) ≤ (a/10)^2}
      {x | Profile.sq (x-Profile.p a) ≤ (a/1000)^2} := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  change Profile.sq (x-Profile.c a) ≤ (a/10)^2 at hx
  change Profile.sq (x-Profile.p a) ≤ (a/1000)^2 at hy
  have h := Profile.offset_bound (Profile.c a - Profile.p a) (x-Profile.p a)
  rw [Profile.separation,sub_sub_sub_cancel_right,← neg_sub x (Profile.c a),sq_neg] at h
  linarith [sq_pos_of_pos ha]

theorem inside_small (ha : 0 < a) {c : Plane} (hc : Profile.sq c = a^2)
    (hx : Profile.sq (x-c) ≤ (a/10)^2) : Profile.sq x < (3*a/2)^2 := by
  have h := Profile.offset_bound x c
  rw [hc] at h
  linarith [sq_pos_of_pos ha]

theorem outer_support (ha : 0 < a) :
    tsupport (outer a) ⊆ {x | Profile.sq x ≤ (5*a/2)^2} := by
  apply closure_minimal
  · intro x hx
    change Profile.sq x ≤ (5*a/2)^2
    by_contra! h
    have hc : Profile.coreCut (2*a) (5*a/2) (Profile.sq x) = 0 := by
      apply ControlFoundations.RadialCutoffs.χ_zero
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ 5*a/2)] using Real.sqrt_le_sqrt h.le
    exact hx (by simp [outer,Profile.atCentre,Profile.spin,hc])
  · apply isClosed_le _ continuous_const
    unfold Profile.sq
    fun_prop

private theorem core (ha : 0 < a) {c : Plane} (hc : Profile.sq c = a^2)
    (hx : Profile.sq (x-c) ≤ (a/10)^2) : outer a x = J x :=
  (rotation_cores ha).1 x ((inside_small ha hc hx).trans
    (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)))

theorem isolate_middle (ha : 0 < a)
    (hx : Profile.sq (x-Profile.c a) ≤ (a/10)^2) :
    Profile.raw a 0 x - J x = middle a x := by
  have h : x ∉ tsupport (seed a) :=
    fun hy => Set.disjoint_left.mp (disjoint_small ha) hx (seed_support a hy)
  rw [raw_sum,Pi.add_apply,Pi.add_apply,core ha (Profile.c_radius a) hx,
    image_eq_zero_of_notMem_tsupport h,add_zero,add_sub_cancel_left]

theorem isolate_seed (ha : 0 < a)
    (hx : Profile.sq (x-Profile.p a) ≤ (a/1000)^2) :
    Profile.raw a 0 x - J x = Z (Profile.p a) (bump (a/1000)) x := by
  have h : x ∉ tsupport (middle a) :=
    fun hy => Set.disjoint_left.mp (disjoint_small ha) (middle_support ha hy) hx
  have hh : Profile.sq (x-Profile.p a) ≤ (a/10)^2 :=
    hx.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  rw [raw_sum,Pi.add_apply,Pi.add_apply,core ha (Profile.p_radius a) hh,
    image_eq_zero_of_notMem_tsupport h,add_zero,add_sub_cancel_left,seed_formula ha]

theorem middle_core (ha : 0 < a) (hx : Profile.sq (x-Profile.c a) < (a/20)^2) :
    Profile.raw a 0 x - J x = J (x-Profile.c a) := by
  rw [isolate_middle ha (hx.le.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2))]
  exact (rotation_cores ha).2 x hx

end SingleControl.Theorems.Vortex
