module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicFlowDerivative
public import FlowAnalysis.FundamentalParameter

@[expose] public section

/-!
# Actual joint smoothness of the constructed complete periodic flow

The complete flow has a uniform quadratic short-time Euler remainder,
derived from its actual ODE, speed bound and Lipschitz vector field.  This
controls simultaneous changes in time and initial position and proves the
joint derivative at time zero. The group law and the separately proved
spatial variational derivative give the joint derivative at every time.
The smooth parameter theorem for linear evolutions then bootstraps the
variational family and flow together through every finite order.
-/

noncomputable section

namespace FlowAnalysis.PeriodicFlowJoint

open Set Filter Metric PeriodicForwardFlow PeriodicFlowVariational PeriodicFlowDerivative
open scoped Topology

abbrev Plane := ℝ × ℝ

theorem flow_lipschitz_time (Z : Field) (x : Plane) :
    LipschitzWith (speedBound Z) (fun t => flow Z t x) :=
  BoundedLipschitzFlow.flow_lipschitz_time _ _ _ _ _ x

theorem flow_displacement_le (Z : Field) (t : ℝ) (x : Plane) :
    ‖flow Z t x - x‖ ≤ (speedBound Z : ℝ) * |t| := by
  simpa only [flow_zero, sub_zero, Real.norm_eq_abs] using
    (flow_lipschitz_time Z x).norm_sub_le t 0

theorem euler_remainder (Z : Field) (t : ℝ) (x : Plane) :
    ‖flow Z t x - x - t • Z.value x‖ ≤
      (lipschitzConstant Z : ℝ) * (speedBound Z : ℝ) * |t| ^ 2 := by
  let R : ℝ → Plane := fun s => flow Z s x - x - s • Z.value x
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

def jointErrorConstant (Z : Field) : ℝ :=
  (lipschitzConstant Z : ℝ) * (speedBound Z : ℝ) + (lipschitzConstant Z : ℝ)

theorem jointErrorConstant_nonneg (Z : Field) : 0 ≤ jointErrorConstant Z := by
  unfold jointErrorConstant
  positivity

theorem joint_zero_remainder (Z : Field) (x : Plane) (q : ℝ × Plane) :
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
theorem flow_hasFDerivAt_zero (Z : Field) (x : Plane) :
    HasFDerivAt (fun q : ℝ × Plane => flow Z q.1 q.2)
      (FlowAccessibility.flowDerivative (Z.value x)) (0, x) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hB : 0 < jointErrorConstant Z + 1 := by
    linarith [jointErrorConstant_nonneg Z]
  have hδ : 0 < ε / (jointErrorConstant Z + 1) := div_pos hε hB
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × Plane) hδ] with q hq
  have hn : ‖q‖ < ε / (jointErrorConstant Z + 1) := by
    simpa only [mem_ball, dist_zero_right] using hq
  have hsmall := (lt_div_iff₀ hB).mp hn
  have he := joint_zero_remainder Z x q
  simp only [Prod.fst_add, Prod.snd_add, zero_add, flow_zero,
    FlowAccessibility.flowDerivative_apply]
  apply he.trans
  nlinarith [norm_nonneg q]

def jointDerivative (Z : Field) (t : ℝ) (x : Plane) : (ℝ × Plane) →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight (Z.value (flow Z t x)) +
    (variational Z t x : Plane →L[ℝ] Plane).comp (ContinuousLinearMap.snd ℝ ℝ Plane)

theorem jointDerivative_apply (Z : Field) (t : ℝ) (x : Plane) (q : ℝ × Plane) :
    jointDerivative Z t x q = q.1 • Z.value (flow Z t x) + variational Z t x q.2 := rfl

/-- Time translation by the actual group law transports the zero-time
joint derivative to every time; the spatial column is the constructed
invertible variational family. -/
theorem flow_hasFDerivAt (Z : Field) (t : ℝ) (x : Plane) :
    HasFDerivAt (fun q : ℝ × Plane => flow Z q.1 q.2) (jointDerivative Z t x) (t, x) := by
  have ht : HasFDerivAt (fun q : ℝ × Plane => q.1 - t)
      (ContinuousLinearMap.fst ℝ ℝ Plane) (t, x) := hasFDerivAt_fst.sub_const t
  have hx : HasFDerivAt (fun q : ℝ × Plane => flow Z t q.2)
      ((variational Z t x : Plane →L[ℝ] Plane).comp (ContinuousLinearMap.snd ℝ ℝ Plane))
      (t, x) := (flow_hasFDerivAt_space Z t x).comp (t, x) hasFDerivAt_snd
  have hinner := ht.prodMk hx
  have ho : HasFDerivAt (fun q : ℝ × Plane => flow Z q.1 q.2)
      (FlowAccessibility.flowDerivative (Z.value (flow Z t x))) (t - t, flow Z t x) := by
    simpa only [sub_self] using flow_hasFDerivAt_zero Z (flow Z t x)
  have h := ho.comp (t, x) hinner
  have hfun : (fun q : ℝ × Plane => flow Z (q.1 - t) (flow Z t q.2)) =
      fun q : ℝ × Plane => flow Z q.1 q.2 := by
    funext q
    rw [← flow_add, sub_add_cancel]
  have hmap : (FlowAccessibility.flowDerivative (Z.value (flow Z t x))).comp
      ((ContinuousLinearMap.fst ℝ ℝ Plane).prod
        ((variational Z t x : Plane →L[ℝ] Plane).comp (ContinuousLinearMap.snd ℝ ℝ Plane))) =
      jointDerivative Z t x := by
    apply ContinuousLinearMap.ext
    intro q
    rfl
  change HasFDerivAt (fun q : ℝ × Plane => flow Z (q.1 - t) (flow Z t q.2)) _ (t, x) at h
  rw [hfun, hmap] at h
  exact h

/-- The variational series retains any finite joint regularity already
known for the flow. This is an actual parameter-dependent ODE theorem. -/
theorem variational_contDiff_of_flow (Z : Field) (n : ℕ)
    (hflow : ContDiff ℝ n (fun q : ℝ × Plane => flow Z q.1 q.2)) :
    ContDiff ℝ n (fun q : ℝ × Plane => (variational Z q.1 q.2 : Plane →L[ℝ] Plane)) := by
  have hA : ContDiff ℝ n (fun q : ℝ × Plane => coefficient Z q.2 q.1) :=
    ((contDiff_infty.mp (derivative_contDiff Z) n).comp hflow).neg
  have h := FundamentalParameter.forward_joint_contDiff_of_order n _ hA
  simpa only [variational, FundamentalOperator.fundamental_coe] using h

theorem jointDerivative_contDiff_of_flow (Z : Field) (n : ℕ)
    (hflow : ContDiff ℝ n (fun q : ℝ × Plane => flow Z q.1 q.2)) :
    ContDiff ℝ n (fun q : ℝ × Plane => jointDerivative Z q.1 q.2) :=
  (contDiff_const.smulRight ((contDiff_infty.mp Z.smooth n).comp hflow)).add
    ((variational_contDiff_of_flow Z n hflow).clm_comp contDiff_const)

/-- The complete flow manufactured from a smooth periodic field is jointly
C-infinity in time and initial position. No flow regularity is a premise. -/
theorem flow_contDiff (Z : Field) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => flow Z q.1 q.2) := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr (flow_continuous Z)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun q => jointDerivative Z q.1 q.2, jointDerivative_contDiff_of_flow Z n ih,
      fun q => flow_hasFDerivAt Z q.1 q.2⟩

theorem variational_joint_contDiff (Z : Field) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => (variational Z q.1 q.2 : Plane →L[ℝ] Plane)) :=
  contDiff_infty.mpr fun n => variational_contDiff_of_flow Z n (contDiff_infty.mp (flow_contDiff Z) n)

theorem inverse_flow_joint_contDiff (Z : Field) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => (flowHomeomorph Z q.1).symm q.2) :=
  (flow_contDiff Z).comp (contDiff_fst.neg.prodMk contDiff_snd)

end FlowAnalysis.PeriodicFlowJoint
