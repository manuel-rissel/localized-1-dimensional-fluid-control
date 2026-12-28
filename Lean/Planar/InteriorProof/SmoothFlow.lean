module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.BoundedLipschitzFlow
public import FlowAnalysis.FlowAccessibility
public import FlowAnalysis.FundamentalParameter
public import FlowAnalysis.FundamentalOperator
public import FlowAnalysis.LinearEvolutionParameter

/-!
# Joint smoothness for flows with bounded first and second derivatives

Adapted from the variational, derivative and joint regularity proofs in
`FlowAnalysis.PeriodicFlowVariational`, `FlowAnalysis.PeriodicFlowDerivative`
and `FlowAnalysis.PeriodicFlowJoint`. We keep the bounded Lipschitz flow and
the fundamental operator for the variational equation. The estimates below
also cover a suspended velocity field on the three-dimensional space of
time and position. Periodicity is unnecessary once the bounds are given.
-/
@[expose] public noncomputable section
namespace Planar.Interior.SmoothFlow
open FlowAnalysis Set Filter Metric
open scoped Topology NNReal ContDiff

structure VectorField (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  value : E → E
  smooth : ContDiff ℝ ∞ value
  speedBound : ℝ≥0
  lipschitzConstant : ℝ≥0
  derivativeLipschitzConstant : ℝ≥0
  norm_le_speedBound : ∀ x, ‖value x‖ ≤ speedBound
  value_lipschitz : LipschitzWith lipschitzConstant value
  derivative_lipschitz : LipschitzWith derivativeLipschitzConstant (fderiv ℝ value)

open Planar.Interior.SmoothFlow.VectorField
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def flow (Z : VectorField E) (t : ℝ) (p : E) : E :=
  BoundedLipschitzFlow.flow Z.value (speedBound Z) (lipschitzConstant Z)
    (value_lipschitz Z) (norm_le_speedBound Z) t p

theorem flow_zero (Z : VectorField E) (p : E) : flow Z 0 p = p :=
  BoundedLipschitzFlow.flow_zero _ _ _ _ _ p

theorem flow_hasDerivAt (Z : VectorField E) (t : ℝ) (p : E) :
    HasDerivAt (fun s => flow Z s p) (Z.value (flow Z t p)) t :=
  BoundedLipschitzFlow.flow_hasDerivAt _ _ _ _ _ t p

theorem flow_add (Z : VectorField E) (s t : ℝ) (p : E) :
    flow Z (s + t) p = flow Z s (flow Z t p) :=
  BoundedLipschitzFlow.flow_add _ _ _ _ _ s t p

theorem flow_neg_left (Z : VectorField E) (t : ℝ) (p : E) :
    flow Z (-t) (flow Z t p) = p :=
  BoundedLipschitzFlow.flow_neg_left _ _ _ _ _ t p

theorem flow_neg_right (Z : VectorField E) (t : ℝ) (p : E) :
    flow Z t (flow Z (-t) p) = p :=
  BoundedLipschitzFlow.flow_neg_right _ _ _ _ _ t p

theorem flow_continuous (Z : VectorField E) : Continuous (fun q : ℝ × E => flow Z q.1 q.2) :=
  BoundedLipschitzFlow.flow_continuous _ _ _ _ _

theorem flow_dist_le (Z : VectorField E) (t : ℝ) (p q : E) :
    dist (flow Z t p) (flow Z t q) ≤
      dist p q * Real.exp ((lipschitzConstant Z : ℝ) * |t|) :=
  BoundedLipschitzFlow.flow_dist_le _ _ _ _ _ t p q

omit [CompleteSpace E] in
theorem derivative_contDiff (Z : VectorField E) :
    ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Z.value) :=
  Z.smooth.fderiv_right (by simp)

omit [CompleteSpace E] in
theorem derivative_norm_le (Z : VectorField E) (x : E) :
    ‖fderiv ℝ Z.value x‖ ≤ lipschitzConstant Z :=
  norm_fderiv_le_of_lipschitz ℝ (value_lipschitz Z)

omit [CompleteSpace E] in
theorem quadratic_remainder (Z : VectorField E) (x y : E) :
    ‖Z.value y - Z.value x - fderiv ℝ Z.value x (y - x)‖ ≤
      (derivativeLipschitzConstant Z : ℝ) * ‖y - x‖ ^ 2 := by
  have hb : ∀ u ∈ closedBall x ‖y - x‖,
      ‖fderiv ℝ Z.value u - fderiv ℝ Z.value x‖ ≤
        (derivativeLipschitzConstant Z : ℝ) * ‖y - x‖ := by
    intro u hu
    apply ((derivative_lipschitz Z).norm_sub_le u x).trans
    gcongr
    exact (mem_closedBall_iff_norm.mp hu)
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun u _ => Z.smooth.differentiable (by simp) u) hb
    (mem_closedBall_self (norm_nonneg _))
    (show y ∈ closedBall x ‖y - x‖ by rw [mem_closedBall_iff_norm])
  simpa only [pow_two, mul_assoc] using h

def coefficient (Z : VectorField E) (x : E) (t : ℝ) : E →L[ℝ] E :=
  -fderiv ℝ Z.value (flow Z t x)

theorem coefficient_continuous (Z : VectorField E) (x : E) : Continuous (coefficient Z x) :=
  ((derivative_contDiff Z).continuous.comp
    ((flow_continuous Z).comp (continuous_id.prodMk continuous_const))).neg

theorem coefficient_joint_continuous (Z : VectorField E) :
    Continuous (fun p : ℝ × E => coefficient Z p.2 p.1) :=
  ((derivative_contDiff Z).continuous.comp (flow_continuous Z)).neg

theorem coefficient_norm_le (Z : VectorField E) (x : E) (t : ℝ) :
    ‖coefficient Z x t‖ ≤ lipschitzConstant Z := by
  simpa only [coefficient, norm_neg] using derivative_norm_le Z (flow Z t x)

/-- An invertible continuous linear map, obtained from the convergent
fundamental series. Its identification with the spatial flow derivative
requires a separate remainder argument. -/
def variational (Z : VectorField E) (t : ℝ) (x : E) : E ≃L[ℝ] E :=
  FundamentalOperator.fundamental (coefficient Z x) (coefficient_continuous Z x)
    (lipschitzConstant Z) (lipschitzConstant Z).coe_nonneg
    (coefficient_norm_le Z x) t

theorem variational_zero (Z : VectorField E) (x : E) :
    variational Z 0 x = ContinuousLinearEquiv.refl ℝ E :=
  FundamentalOperator.fundamental_initial _ _ _ _ _

theorem variational_hasDerivAt (Z : VectorField E) (t : ℝ) (x : E) :
    HasDerivAt (fun s => (variational Z s x : E →L[ℝ] E))
      ((fderiv ℝ Z.value (flow Z t x)).comp (variational Z t x : E →L[ℝ] E)) t := by
  simpa only [variational, coefficient, neg_neg] using
    FundamentalOperator.fundamental_hasDerivAt (coefficient Z x)
      (coefficient_continuous Z x) (lipschitzConstant Z)
      (lipschitzConstant Z).coe_nonneg (coefficient_norm_le Z x) t

theorem variational_apply_hasDerivAt (Z : VectorField E) (t : ℝ) (x h : E) :
    HasDerivAt (fun s => variational Z s x h)
      (fderiv ℝ Z.value (flow Z t x) (variational Z t x h)) t := by
  change HasDerivAt (fun s => (variational Z s x : E →L[ℝ] E) h)
    (fderiv ℝ Z.value (flow Z t x) ((variational Z t x : E →L[ℝ] E) h)) t
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.map_zero, add_zero] using
    (variational_hasDerivAt Z t x).clm_apply (hasDerivAt_const t h)

theorem variational_norm_le (Z : VectorField E) (t : ℝ) (x : E) :
    ‖(variational Z t x : E →L[ℝ] E)‖ ≤
      Real.exp ((lipschitzConstant Z : ℝ) * |t|) :=
  FundamentalOperator.fundamental_norm_le _ _ _ _ _ t

theorem trajectory_increment_bound (Z : VectorField E) {σ u T : ℝ}
    (hσ : |σ| ≤ 1) (hu : u ∈ Icc 0 T) (x y : E) :
    ‖flow Z (σ * u) y - flow Z (σ * u) x‖ ≤
      ‖y - x‖ * Real.exp ((lipschitzConstant Z : ℝ) * T) := by
  have ht : |σ * u| ≤ T := by
    rw [abs_mul, abs_of_nonneg hu.1]
    calc |σ| * u ≤ 1 * u := mul_le_mul_of_nonneg_right hσ hu.1
         _ ≤ T := by simpa using hu.2
  apply (show ‖flow Z (σ * u) y - flow Z (σ * u) x‖ ≤
      ‖y - x‖ * Real.exp ((lipschitzConstant Z : ℝ) * |σ * u|) by
    simpa only [dist_eq_norm] using flow_dist_le Z (σ * u) y x).trans
  gcongr

def errorCoefficient (Z : VectorField E) (T : ℝ) : ℝ :=
  (derivativeLipschitzConstant Z : ℝ) * Real.exp ((lipschitzConstant Z : ℝ) * T) ^ 2 /
    ((lipschitzConstant Z : ℝ) + 1) *
      (Real.exp (((lipschitzConstant Z : ℝ) + 1) * T) - 1)

omit [CompleteSpace E] in
theorem errorCoefficient_nonneg (Z : VectorField E) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ errorCoefficient Z T := by
  have he : 1 ≤ Real.exp (((lipschitzConstant Z : ℝ) + 1) * T) :=
    Real.one_le_exp_iff.mpr (by positivity)
  unfold errorCoefficient
  exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (sub_nonneg.mpr he)

theorem variational_error_scaled (Z : VectorField E) (σ T : ℝ)
    (hσ : |σ| ≤ 1) (hT : 0 ≤ T) (x y : E) :
    ‖flow Z (σ * T) y - flow Z (σ * T) x - variational Z (σ * T) x (y - x)‖ ≤
      errorCoefficient Z T * ‖y - x‖ ^ 2 := by
  let K : ℝ≥0 := lipschitzConstant Z + 1
  let ε : ℝ := (derivativeLipschitzConstant Z : ℝ) *
    (‖y - x‖ * Real.exp ((lipschitzConstant Z : ℝ) * T)) ^ 2
  let α : ℝ → E := fun u => flow Z (σ * u) y - flow Z (σ * u) x
  let β : ℝ → E := fun u => variational Z (σ * u) x (y - x)
  let v : ℝ → E → E := fun u z => σ • fderiv ℝ Z.value (flow Z (σ * u) x) z
  let α' : ℝ → E := fun u =>
    σ • (Z.value (flow Z (σ * u) y) - Z.value (flow Z (σ * u) x))
  have hα (u : ℝ) : HasDerivAt α (α' u) u := by
    simpa only [α, α', Function.comp_def, mul_one, smul_sub] using
      ((flow_hasDerivAt Z (σ * u) y).scomp u ((hasDerivAt_id u).const_mul σ)).fun_sub
        ((flow_hasDerivAt Z (σ * u) x).scomp u ((hasDerivAt_id u).const_mul σ))
  have hβ (u : ℝ) : HasDerivAt β (v u (β u)) u := by
    simpa only [β, v, Function.comp_def, mul_one] using
      (variational_apply_hasDerivAt Z (σ * u) x (y - x)).scomp u
        ((hasDerivAt_id u).const_mul σ)
  have hv (u : ℝ) : LipschitzWith K (v u) := by
    have hnorm : ‖σ • fderiv ℝ Z.value (flow Z (σ * u) x)‖ ≤ (K : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |σ| * ‖fderiv ℝ Z.value (flow Z (σ * u) x)‖ ≤
          1 * (lipschitzConstant Z : ℝ) :=
            mul_le_mul hσ (derivative_norm_le Z _) (norm_nonneg _) zero_le_one
           _ ≤ (K : ℝ) := by simp only [K, NNReal.coe_add, NNReal.coe_one, one_mul]; linarith
    exact (σ • fderiv ℝ Z.value (flow Z (σ * u) x)).lipschitzWith.weaken
      (by exact_mod_cast hnorm)
  have herr (u : ℝ) (hu : u ∈ Ico 0 T) : dist (α' u) (v u (α u)) ≤ ε := by
    have hq := quadratic_remainder Z (flow Z (σ * u) x) (flow Z (σ * u) y)
    have hd := trajectory_increment_bound Z hσ (Ico_subset_Icc_self hu) x y
    rw [dist_eq_norm]
    change ‖σ • (Z.value (flow Z (σ * u) y) - Z.value (flow Z (σ * u) x)) -
      σ • fderiv ℝ Z.value (flow Z (σ * u) x)
        (flow Z (σ * u) y - flow Z (σ * u) x)‖ ≤ ε
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ 1 * ((derivativeLipschitzConstant Z : ℝ) *
          ‖flow Z (σ * u) y - flow Z (σ * u) x‖ ^ 2) :=
        mul_le_mul hσ hq (norm_nonneg _) zero_le_one
      _ ≤ ε := by dsimp [ε]; simp only [one_mul]; gcongr
  have h := dist_le_of_approx_trajectories_ODE hv
    (HasDerivAt.continuousOn (fun u _ => hα u))
    (fun u _ => (hα u).hasDerivWithinAt) herr
    (HasDerivAt.continuousOn (fun u _ => hβ u))
    (fun u _ => (hβ u).hasDerivWithinAt)
    (εg := 0) (fun _ _ => by simp only [dist_self, le_refl])
    (δ := 0) (a := 0) (b := T)
    (by simp only [α, β, mul_zero, flow_zero, variational_zero,
      ContinuousLinearEquiv.refl_apply, dist_self, le_refl]) T ⟨hT, le_rfl⟩
  have hK : (K : ℝ) ≠ 0 := by dsimp [K]; positivity
  simp only [add_zero, sub_zero, gronwallBound_of_K_ne_0 hK, zero_mul, zero_add] at h
  change dist (α T) (β T) ≤ ε / (K : ℝ) * (Real.exp ((K : ℝ) * T) - 1) at h
  rw [dist_eq_norm] at h
  change ‖flow Z (σ * T) y - flow Z (σ * T) x - variational Z (σ * T) x (y - x)‖ ≤ _ at h
  apply h.trans_eq
  dsimp [ε, K, errorCoefficient]
  ring

theorem variational_error (Z : VectorField E) (t : ℝ) (x y : E) :
    ‖flow Z t y - flow Z t x - variational Z t x (y - x)‖ ≤
      errorCoefficient Z |t| * ‖y - x‖ ^ 2 := by
  by_cases ht : 0 ≤ t
  · simpa only [one_mul, abs_of_nonneg ht] using
      variational_error_scaled Z 1 t (by norm_num) ht x y
  · have hn : 0 ≤ -t := by linarith
    simpa only [neg_one_mul, neg_neg, abs_of_neg (lt_of_not_ge ht)] using
      variational_error_scaled Z (-1) (-t) (by norm_num) hn x y

theorem flow_hasFDerivAt_space (Z : VectorField E) (t : ℝ) (x : E) :
    HasFDerivAt (flow Z t) (variational Z t x : E →L[ℝ] E) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc := errorCoefficient_nonneg Z (abs_nonneg t)
  have hδ : 0 < ε / (errorCoefficient Z |t| + 1) := div_pos hε (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  have hnorm : ‖h‖ < ε / (errorCoefficient Z |t| + 1) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hsmall : (errorCoefficient Z |t| + 1) * ‖h‖ < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ (by linarith)).mp hnorm
  have he := variational_error Z t x (x + h)
  simp only [add_sub_cancel_left] at he
  apply he.trans
  nlinarith [norm_nonneg h, mul_nonneg hc (norm_nonneg h)]

theorem flow_lipschitz_time (Z : VectorField E) (x : E) :
    LipschitzWith (speedBound Z) (fun t => flow Z t x) :=
  BoundedLipschitzFlow.flow_lipschitz_time _ _ _ _ _ x

theorem flow_displacement_le (Z : VectorField E) (t : ℝ) (x : E) :
    ‖flow Z t x - x‖ ≤ (speedBound Z : ℝ) * |t| := by
  simpa only [flow_zero, sub_zero, Real.norm_eq_abs] using
    (flow_lipschitz_time Z x).norm_sub_le t 0

theorem euler_remainder (Z : VectorField E) (t : ℝ) (x : E) :
    ‖flow Z t x - x - t • Z.value x‖ ≤
      (lipschitzConstant Z : ℝ) * (speedBound Z : ℝ) * |t| ^ 2 := by
  let R : ℝ → E := fun s => flow Z s x - x - s • Z.value x
  have hd (s : ℝ) : HasDerivAt R (Z.value (flow Z s x) - Z.value x) s := by
    simpa only [R, id_eq, one_smul] using
      ((flow_hasDerivAt Z s x).sub_const x).fun_sub ((hasDerivAt_id s).smul_const (Z.value x))
  have hb : ∀ s ∈ uIcc (0 : ℝ) t,
      ‖Z.value (flow Z s x) - Z.value x‖ ≤
        (lipschitzConstant Z : ℝ) * (speedBound Z : ℝ) * |t| := by
    intro s hs
    have habs : |s| ≤ |t| := by
      simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hs
    calc
      _ ≤ (lipschitzConstant Z : ℝ) * ‖flow Z s x - x‖ :=
        (value_lipschitz Z).norm_sub_le _ _
      _ ≤ (lipschitzConstant Z : ℝ) * ((speedBound Z : ℝ) * |s|) := by
        gcongr
        exact flow_displacement_le Z s x
      _ ≤ (lipschitzConstant Z : ℝ) * (speedBound Z : ℝ) * |t| := by
        rw [mul_assoc]
        gcongr
  have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb (left_mem_uIcc) (right_mem_uIcc)
  simpa only [R, flow_zero, zero_smul, sub_self, sub_zero, Real.norm_eq_abs,
    pow_two, mul_assoc] using h

def jointErrorConstant (Z : VectorField E) : ℝ :=
  (lipschitzConstant Z : ℝ) * (speedBound Z : ℝ) + (lipschitzConstant Z : ℝ)

omit [CompleteSpace E] in
theorem jointErrorConstant_nonneg (Z : VectorField E) : 0 ≤ jointErrorConstant Z := by
  unfold jointErrorConstant
  positivity

theorem joint_zero_remainder (Z : VectorField E) (x : E) (q : ℝ × E) :
    ‖flow Z q.1 (x + q.2) - x - (q.1 • Z.value x + q.2)‖ ≤
      jointErrorConstant Z * ‖q‖ ^ 2 := by
  have he : flow Z q.1 (x + q.2) - x - (q.1 • Z.value x + q.2) =
      (flow Z q.1 (x + q.2) - (x + q.2) - q.1 • Z.value (x + q.2)) +
        q.1 • (Z.value (x + q.2) - Z.value x) := by
    rw [smul_sub]
    abel
  rw [he]
  have htime : |q.1| ≤ ‖q‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le q
  have hspace : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
  have hv : ‖Z.value (x + q.2) - Z.value x‖ ≤ (lipschitzConstant Z : ℝ) * ‖q.2‖ := by
    simpa only [add_sub_cancel_left] using (value_lipschitz Z).norm_sub_le (x + q.2) x
  calc
    _ ≤ ‖flow Z q.1 (x + q.2) - (x + q.2) - q.1 • Z.value (x + q.2)‖ +
        ‖q.1 • (Z.value (x + q.2) - Z.value x)‖ := norm_add_le _ _
    _ ≤ (lipschitzConstant Z : ℝ) * (speedBound Z : ℝ) * |q.1| ^ 2 +
        |q.1| * ((lipschitzConstant Z : ℝ) * ‖q.2‖) := by
      apply add_le_add (euler_remainder Z q.1 (x + q.2))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    _ ≤ (lipschitzConstant Z : ℝ) * (speedBound Z : ℝ) * ‖q‖ ^ 2 +
        ‖q‖ * ((lipschitzConstant Z : ℝ) * ‖q‖) := by
      gcongr
    _ = jointErrorConstant Z * ‖q‖ ^ 2 := by unfold jointErrorConstant; ring

/-- Simultaneous variation in time and spatial label has the actual
derivative (tau,h) |-> tau Z(x)+h at time zero. -/
theorem flow_hasFDerivAt_zero (Z : VectorField E) (x : E) :
    HasFDerivAt (fun q : ℝ × E => flow Z q.1 q.2)
      (FlowAccessibility.flowDerivative (Z.value x)) (0, x) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hB : 0 < jointErrorConstant Z + 1 := by
    linarith [jointErrorConstant_nonneg Z]
  have hδ : 0 < ε / (jointErrorConstant Z + 1) := div_pos hε hB
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × E) hδ] with q hq
  have hn : ‖q‖ < ε / (jointErrorConstant Z + 1) := by
    simpa only [mem_ball, dist_zero_right] using hq
  have hsmall := (lt_div_iff₀ hB).mp hn
  have he := joint_zero_remainder Z x q
  simp only [Prod.fst_add, Prod.snd_add, zero_add, flow_zero,
    FlowAccessibility.flowDerivative_apply]
  apply he.trans
  nlinarith [norm_nonneg q]

def jointDerivative (Z : VectorField E) (t : ℝ) (x : E) : (ℝ × E) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight (Z.value (flow Z t x)) +
    (variational Z t x : E →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ ℝ E)

theorem jointDerivative_apply (Z : VectorField E) (t : ℝ) (x : E) (q : ℝ × E) :
    jointDerivative Z t x q = q.1 • Z.value (flow Z t x) + variational Z t x q.2 := rfl

/-- Time translation by the actual group law transports the zero-time
joint derivative to every time; the spatial column is the constructed
invertible variational family. -/
theorem flow_hasFDerivAt (Z : VectorField E) (t : ℝ) (x : E) :
    HasFDerivAt (fun q : ℝ × E => flow Z q.1 q.2) (jointDerivative Z t x) (t, x) := by
  have ht : HasFDerivAt (fun q : ℝ × E => q.1 - t)
      (ContinuousLinearMap.fst ℝ ℝ E) (t, x) := hasFDerivAt_fst.sub_const t
  have hx : HasFDerivAt (fun q : ℝ × E => flow Z t q.2)
      ((variational Z t x : E →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x) := (flow_hasFDerivAt_space Z t x).comp (t, x) hasFDerivAt_snd
  have hinner := ht.prodMk hx
  have ho : HasFDerivAt (fun q : ℝ × E => flow Z q.1 q.2)
      (FlowAccessibility.flowDerivative (Z.value (flow Z t x))) (t - t, flow Z t x) := by
    simpa only [sub_self] using flow_hasFDerivAt_zero Z (flow Z t x)
  have h := ho.comp (t, x) hinner
  have hfun : (fun q : ℝ × E => flow Z (q.1 - t) (flow Z t q.2)) =
      fun q : ℝ × E => flow Z q.1 q.2 := by
    funext q
    rw [← flow_add, sub_add_cancel]
  have hmap : (FlowAccessibility.flowDerivative (Z.value (flow Z t x))).comp
      ((ContinuousLinearMap.fst ℝ ℝ E).prod
        ((variational Z t x : E →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ ℝ E))) =
      jointDerivative Z t x := by
    apply ContinuousLinearMap.ext
    intro q
    rfl
  change HasFDerivAt (fun q : ℝ × E => flow Z (q.1 - t) (flow Z t q.2)) _ (t, x) at h
  rw [hfun, hmap] at h
  exact h

variable [FiniteDimensional ℝ E]

/-- The variational series retains any finite joint regularity already
known for the flow. This is an actual parameter-dependent ODE theorem. -/
theorem variational_contDiff_of_flow (Z : VectorField E) (n : ℕ)
    (hflow : ContDiff ℝ n (fun q : ℝ × E => flow Z q.1 q.2)) :
    ContDiff ℝ n (fun q : ℝ × E => (variational Z q.1 q.2 : E →L[ℝ] E)) := by
  have hA : ContDiff ℝ n (fun q : ℝ × E => coefficient Z q.2 q.1) :=
    ((contDiff_infty.mp (derivative_contDiff Z) n).comp hflow).neg
  have h := FundamentalParameter.forward_joint_contDiff_of_order n _ hA
  simpa only [variational, FundamentalOperator.fundamental_coe] using h

theorem jointDerivative_contDiff_of_flow (Z : VectorField E) (n : ℕ)
    (hflow : ContDiff ℝ n (fun q : ℝ × E => flow Z q.1 q.2)) :
    ContDiff ℝ n (fun q : ℝ × E => jointDerivative Z q.1 q.2) :=
  (contDiff_const.smulRight ((contDiff_infty.mp Z.smooth n).comp hflow)).add
    ((variational_contDiff_of_flow Z n hflow).clm_comp contDiff_const)

/-- The complete flow manufactured from a smooth bounded field is jointly
C-infinity in time and initial position. No flow regularity is a premise. -/
theorem flow_contDiff (Z : VectorField E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E => flow Z q.1 q.2) := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr (flow_continuous Z)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun q => jointDerivative Z q.1 q.2, jointDerivative_contDiff_of_flow Z n ih,
      fun q => flow_hasFDerivAt Z q.1 q.2⟩

end Planar.Interior.SmoothFlow
