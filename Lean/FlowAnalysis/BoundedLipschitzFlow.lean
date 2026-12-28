module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

/-!
# Genuine complete flows of bounded globally Lipschitz vector fields

Finite-interval Picard solutions are constructed on arbitrary time intervals.
Uniqueness makes them compatible, so their diagonal selection is a genuine
solution at every real time. No complete-flow existence hypothesis is used.
-/

noncomputable section

namespace FlowAnalysis.BoundedLipschitzFlow

open Set Filter Metric
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (f : E → E) (L K : ℝ≥0) (hlip : LipschitzWith K f)
  (hbound : ∀ x, ‖f x‖ ≤ L)

include hlip hbound in
theorem exists_interval_solution (x : E) (R : ℝ≥0) :
    ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Icc (-(R : ℝ)) R,
      HasDerivWithinAt α (f (α t)) (Icc (-(R : ℝ)) R) t := by
  have hpl : IsPicardLindelof (fun _ : ℝ => f)
      (tmin := -(R : ℝ)) (tmax := R)
      ⟨0, by simp⟩ x (L * R) 0 L K := by
    apply IsPicardLindelof.of_time_independent
      (fun y _ => hbound y) hlip.lipschitzOnWith
    simp
  simpa using hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

def intervalSolution (x : E) (R : ℝ≥0) : ℝ → E :=
  Classical.choose (exists_interval_solution f L K hlip hbound x R)

theorem intervalSolution_zero (x : E) (R : ℝ≥0) :
    intervalSolution f L K hlip hbound x R 0 = x :=
  (Classical.choose_spec (exists_interval_solution f L K hlip hbound x R)).1

theorem intervalSolution_hasDerivWithinAt (x : E) (R : ℝ≥0)
    {t : ℝ} (ht : t ∈ Icc (-(R : ℝ)) R) :
    HasDerivWithinAt (intervalSolution f L K hlip hbound x R)
      (f (intervalSolution f L K hlip hbound x R t)) (Icc (-(R : ℝ)) R) t :=
  (Classical.choose_spec (exists_interval_solution f L K hlip hbound x R)).2 t ht

theorem intervalSolution_hasDerivAt (x : E) (R : ℝ≥0)
    {t : ℝ} (ht : t ∈ Ioo (-(R : ℝ)) R) :
    HasDerivAt (intervalSolution f L K hlip hbound x R)
      (f (intervalSolution f L K hlip hbound x R t)) t :=
  (intervalSolution_hasDerivWithinAt f L K hlip hbound x R
    (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem intervalSolution_eq (x : E) (R S : ℝ≥0) {t : ℝ}
    (htR : |t| < R) (htS : |t| < S) :
    intervalSolution f L K hlip hbound x R t =
      intervalSolution f L K hlip hbound x S t := by
  let a : ℝ := min R S
  have ha : 0 < a := lt_min
    ((abs_nonneg t).trans_lt htR) ((abs_nonneg t).trans_lt htS)
  have hRS : ∀ u ∈ Ioo (-a) a,
      u ∈ Ioo (-(R : ℝ)) R ∧ u ∈ Ioo (-(S : ℝ)) S := by
    intro u hu
    have hR : a ≤ (R : ℝ) := min_le_left _ _
    have hS : a ≤ (S : ℝ) := min_le_right _ _
    constructor <;> constructor <;> linarith [hu.1, hu.2]
  have heq := ODE_solution_unique_of_mem_Ioo
    (v := fun _ : ℝ => f) (s := fun _ => Set.univ)
    (fun _ _ => hlip.lipschitzOnWith)
    (t₀ := 0) (a := -a) (b := a) (by constructor <;> linarith)
    (fun u hu => ⟨intervalSolution_hasDerivAt f L K hlip hbound x R (hRS u hu).1,
      Set.mem_univ _⟩)
    (fun u hu => ⟨intervalSolution_hasDerivAt f L K hlip hbound x S (hRS u hu).2,
      Set.mem_univ _⟩)
    (by rw [intervalSolution_zero, intervalSolution_zero])
  exact heq ((abs_lt.mp (lt_min htR htS)))

/-- A selected complete trajectory, obtained from compatible finite-interval
solutions. Its dependence on the observation time in the selection will be
removed locally by uniqueness before differentiating. -/
def flow (t : ℝ) (x : E) : E :=
  intervalSolution f L K hlip hbound x (‖t‖₊ + 1) t

theorem flow_eq_intervalSolution (x : E) (R : ℝ≥0) {t : ℝ} (ht : |t| < R) :
    flow f L K hlip hbound t x = intervalSolution f L K hlip hbound x R t := by
  apply intervalSolution_eq f L K hlip hbound x (‖t‖₊ + 1) R
  · simp only [NNReal.coe_add, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs]
    linarith
  · exact ht

theorem flow_zero (x : E) : flow f L K hlip hbound 0 x = x :=
  intervalSolution_zero f L K hlip hbound x _

theorem flow_hasDerivAt (t : ℝ) (x : E) :
    HasDerivAt (fun s => flow f L K hlip hbound s x)
      (f (flow f L K hlip hbound t x)) t := by
  let R : ℝ≥0 := ‖t‖₊ + 1
  have ht : |t| < (R : ℝ) := by
    simp only [R, NNReal.coe_add, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs]
    linarith
  have he : (fun s => flow f L K hlip hbound s x) =ᶠ[𝓝 t]
      intervalSolution f L K hlip hbound x R := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with s hs
    exact flow_eq_intervalSolution f L K hlip hbound x R (abs_lt.mpr hs)
  rw [flow_eq_intervalSolution f L K hlip hbound x R ht]
  exact (intervalSolution_hasDerivAt f L K hlip hbound x R
    (abs_lt.mp ht)).congr_of_eventuallyEq he

theorem flow_continuous_time (x : E) : Continuous (fun t => flow f L K hlip hbound t x) :=
  continuous_iff_continuousAt.mpr (fun t => (flow_hasDerivAt f L K hlip hbound t x).continuousAt)

omit [CompleteSpace E] in
include hlip in
theorem solution_unique {α β : ℝ → E}
    (hα : ∀ t, HasDerivAt α (f (α t)) t)
    (hβ : ∀ t, HasDerivAt β (f (β t)) t)
    {t₀ : ℝ} (heq : α t₀ = β t₀) : α = β :=
  ODE_solution_unique_univ (s := fun _ => Set.univ)
    (fun _ => hlip.lipschitzOnWith)
    (fun t => ⟨hα t, Set.mem_univ _⟩) (fun t => ⟨hβ t, Set.mem_univ _⟩) heq

theorem flow_add (s t : ℝ) (x : E) :
    flow f L K hlip hbound (s + t) x =
      flow f L K hlip hbound s (flow f L K hlip hbound t x) := by
  have hα : ∀ r, HasDerivAt (fun u => flow f L K hlip hbound (u + t) x)
      (f (flow f L K hlip hbound (r + t) x)) r := by
    intro r
    simpa only [Function.comp_def, id_eq, one_smul] using (flow_hasDerivAt f L K hlip hbound (r + t) x).scomp r
      ((hasDerivAt_id r).add_const t)
  exact congrFun (solution_unique f K hlip hα
    (fun r => flow_hasDerivAt f L K hlip hbound r (flow f L K hlip hbound t x))
    (t₀ := 0) (by simp only [zero_add, flow_zero])) s

theorem flow_neg_left (t : ℝ) (x : E) :
    flow f L K hlip hbound (-t) (flow f L K hlip hbound t x) = x := by
  rw [← flow_add, neg_add_cancel, flow_zero]

theorem flow_neg_right (t : ℝ) (x : E) :
    flow f L K hlip hbound t (flow f L K hlip hbound (-t) x) = x := by
  rw [← flow_add, add_neg_cancel, flow_zero]

def flowEquiv (t : ℝ) : E ≃ E where
  toFun := flow f L K hlip hbound t
  invFun := flow f L K hlip hbound (-t)
  left_inv := flow_neg_left f L K hlip hbound t
  right_inv := flow_neg_right f L K hlip hbound t

theorem flow_lipschitz_time (x : E) :
    LipschitzWith L (fun t => flow f L K hlip hbound t x) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun t => (flow_hasDerivAt f L K hlip hbound t x).differentiableAt)
  intro t
  rw [(flow_hasDerivAt f L K hlip hbound t x).deriv]
  exact_mod_cast hbound (flow f L K hlip hbound t x)

/-- The usual exponential dependence on the initial condition, proved for
positive and negative times by the actual trajectory comparison theorem. -/
theorem flow_dist_le (t : ℝ) (x y : E) :
    dist (flow f L K hlip hbound t x) (flow f L K hlip hbound t y) ≤
      dist x y * Real.exp ((K : ℝ) * |t|) := by
  by_cases ht : 0 ≤ t
  · have h := dist_le_of_trajectories_ODE (v := fun _ : ℝ => f)
      (fun _ => hlip) (flow_continuous_time f L K hlip hbound x).continuousOn
      (fun r _ => (flow_hasDerivAt f L K hlip hbound r x).hasDerivWithinAt)
      (flow_continuous_time f L K hlip hbound y).continuousOn
      (fun r _ => (flow_hasDerivAt f L K hlip hbound r y).hasDerivWithinAt)
      (a := 0) (b := t) (δ := dist x y) (by simp only [flow_zero, le_refl])
      t ⟨ht, le_rfl⟩
    simpa only [sub_zero, abs_of_nonneg ht] using h
  · have hneg (z : E) (r : ℝ) :
        HasDerivAt (fun s => flow f L K hlip hbound (-s) z)
          (-f (flow f L K hlip hbound (-r) z)) r := by
      simpa only [Function.comp_def, neg_one_smul] using
        (flow_hasDerivAt f L K hlip hbound (-r) z).scomp r (hasDerivAt_neg r)
    have h := dist_le_of_trajectories_ODE (v := fun (_ : ℝ) z => -f z)
      (fun _ => hlip.neg)
      ((flow_continuous_time f L K hlip hbound x).comp continuous_neg).continuousOn
      (fun r _ => (hneg x r).hasDerivWithinAt)
      ((flow_continuous_time f L K hlip hbound y).comp continuous_neg).continuousOn
      (fun r _ => (hneg y r).hasDerivWithinAt)
      (a := 0) (b := -t) (δ := dist x y)
      (by simp only [Function.comp_apply, neg_zero, flow_zero, le_refl])
      (-t) ⟨by linarith, le_rfl⟩
    simpa only [Function.comp_apply, neg_neg, sub_zero, abs_of_neg (lt_of_not_ge ht)] using h

theorem flow_lipschitz_space (t : ℝ) :
    LipschitzWith ⟨Real.exp ((K : ℝ) * |t|), (Real.exp_pos _).le⟩
      (flow f L K hlip hbound t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (flow f L K hlip hbound t x) (flow f L K hlip hbound t y) ≤
    Real.exp ((K : ℝ) * |t|) * dist x y
  simpa only [mul_comm] using flow_dist_le f L K hlip hbound t x y

theorem flow_continuous_space (t : ℝ) : Continuous (flow f L K hlip hbound t) :=
  (flow_lipschitz_space f L K hlip hbound t).continuous

theorem flow_joint_dist_le (s t : ℝ) (x y : E) :
    dist (flow f L K hlip hbound s x) (flow f L K hlip hbound t y) ≤
      dist x y * Real.exp ((K : ℝ) * |s|) + (L : ℝ) * dist s t := by
  exact (dist_triangle _ (flow f L K hlip hbound s y) _).trans
    (add_le_add (flow_dist_le f L K hlip hbound s x y)
      ((flow_lipschitz_time f L K hlip hbound y).dist_le_mul s t))

theorem flow_continuous : Continuous (fun p : ℝ × E => flow f L K hlip hbound p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun q : ℝ × E =>
      dist q.2 p.2 * Real.exp ((K : ℝ) * |q.1|) + (L : ℝ) * dist q.1 p.1)
      (𝓝 p) (𝓝 0) := by
    have hcont : Continuous (fun q : ℝ × E =>
        dist q.2 p.2 * Real.exp ((K : ℝ) * |q.1|) + (L : ℝ) * dist q.1 p.1) :=
      ((continuous_snd.dist continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs))).add
        (continuous_const.mul (continuous_fst.dist continuous_const))
    simpa only [ContinuousAt, dist_self, zero_mul, mul_zero, zero_add] using
      hcont.continuousAt (x := p)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun q => flow_joint_dist_le f L K hlip hbound q.1 p.1 q.2 p.2) hlim

def flowHomeomorph (t : ℝ) : E ≃ₜ E where
  toEquiv := flowEquiv f L K hlip hbound t
  continuous_toFun := flow_continuous_space f L K hlip hbound t
  continuous_invFun := flow_continuous_space f L K hlip hbound (-t)

theorem flow_translation (a : E) (ha : ∀ x, f (x + a) = f x)
    (t : ℝ) (x : E) :
    flow f L K hlip hbound t (x + a) = flow f L K hlip hbound t x + a := by
  have hright (s : ℝ) : HasDerivAt (fun r => flow f L K hlip hbound r x + a)
      (f (flow f L K hlip hbound s x + a)) s := by
    rw [ha]
    exact (flow_hasDerivAt f L K hlip hbound s x).add_const a
  exact congrFun (solution_unique f K hlip
    (fun s => flow_hasDerivAt f L K hlip hbound s (x + a)) hright
    (t₀ := 0) (by rw [flow_zero, flow_zero])) t

/-- Smoothness in time follows by bootstrapping the actual ODE. This is a
statement about time curves; it does not assert joint spatial smoothness. -/
theorem flow_contDiff_time (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => flow f L K hlip hbound t x) := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr (flow_continuous_time f L K hlip hbound x)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (flow_hasDerivAt f L K hlip hbound t x).differentiableAt,
      by simp, ?_⟩
    have hd : deriv (fun t => flow f L K hlip hbound t x) =
        fun t => f (flow f L K hlip hbound t x) :=
      funext (fun t => (flow_hasDerivAt f L K hlip hbound t x).deriv)
    rw [hd]
    exact (contDiff_infty.mp hf n).comp ih

end FlowAnalysis.BoundedLipschitzFlow

end
