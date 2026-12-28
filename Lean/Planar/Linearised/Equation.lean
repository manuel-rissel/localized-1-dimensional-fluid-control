module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Series

/-! # The abstract integral equation (A.17) with a source -/
@[expose] public noncomputable section
namespace Planar.Linearised
open Set Filter MeasureTheory
open scoped Interval Topology
variable {S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => Time S
set_option maxHeartbeats 1500000

/-- Bounds and strong continuity of the nonlocal term. -/
structure Perturbation (S : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  op : Time S → E →L[ℝ] E
  strong : Continuous (fun p : Time S × E => op p.1 p.2)
  bound : ℝ
  nonneg : 0 ≤ bound
  estimate : ∀ r, ‖op r‖ ≤ bound

namespace Kernel
variable (U : Kernel S E) (N : Perturbation S E)

/-- Transport followed backwards to the integration variable and then
composition with the negative nonlocal term. -/
def correction : Kernel S E where
  time := U.time
  op t r := -((U.op t r).comp (N.op r))
  strong := (U.strong.comp (continuous_fst.prodMk
    (N.strong.comp (continuous_fst.snd.prodMk continuous_snd)))).neg
  bound := U.bound * N.bound
  nonneg := mul_nonneg U.nonneg N.nonneg
  estimate t r := by
    rw [norm_neg]
    exact ((U.op t r).opNorm_comp_le (N.op r)).trans
      (mul_le_mul (U.estimate t r) (N.estimate r) (norm_nonneg _) U.nonneg)

/-- The first two terms on the right of (A.17). -/
def data (x : E) (g : C(I,E)) : C(I × I,E) :=
  ⟨fun p => U.op p.2 p.1 x, U.strong.comp
    ((continuous_snd.prodMk continuous_fst).prodMk continuous_const)⟩ +
    U.integral ⟨fun p => g p.2, g.continuous.comp continuous_snd⟩

def run (x : E) (g : C(I,E)) : C(I × I,E) := (U.correction N).solve (U.data x g)

/-- Evaluate a continuous source along the kernel at a fixed final time. -/
def carry (t : I) (g : I → E) (r : ℝ) := U.op t (U.clip r) (g (U.clip r))

omit [CompleteSpace E] in
theorem carry_continuous (t : I) {g : I → E} (hg : Continuous g) :
    Continuous (U.carry t g) :=
  U.strong.comp ((continuous_const.prodMk U.clip_continuous).prodMk
    (hg.comp U.clip_continuous))

def Mild (x : E) (g : C(I,E)) (s : I) (w : I → E) : Prop :=
  Continuous w ∧ ∀ t : I, w t = U.op t s x + (∫ r in (s:ℝ)..(t:ℝ), U.carry t g r) -
      ∫ r in (s:ℝ)..(t:ℝ), U.carry t (fun a => N.op a (w a)) r

theorem equation_A_17 (x : E) (g : C(I,E)) (s : I) :
    U.Mild N x g s (fun t => U.run N x g (s,t)) := by
  refine ⟨(U.run N x g).continuous.comp (continuous_const.prodMk continuous_id),?_⟩
  intro t
  have he := DFunLike.congr_fun ((U.correction N).solve_eq (U.data x g)) (s,t)
  change U.run N x g (s,t) = U.data x g (s,t) +
    (∫ r in (s:ℝ)..(t:ℝ), -U.carry t (fun a => N.op a (U.run N x g (s,a))) r) at he
  rw [intervalIntegral.integral_neg,← sub_eq_add_neg] at he
  exact he

/-- Uniqueness for arbitrary continuous solutions on one interval. -/
theorem Mild.unique {U : Kernel S E} {N : Perturbation S E} {x : E} {g : C(I,E)}
    {s : I} {w v : I → E} (h : U.Mild N x g s w) (k : U.Mild N x g s v) : w = v := by
  let a : C(I × I,E) := ⟨fun p => w p.2,h.1.comp continuous_snd⟩
  let b : C(I × I,E) := ⟨fun p => v p.2,k.1.comp continuous_snd⟩
  have he (t : I) : a (s,t) - b (s,t) = (U.correction N).step (a-b) (s,t) := by
    rw [map_sub,ContinuousMap.sub_apply]
    change w t - v t =
      (∫ r in (s:ℝ)..(t:ℝ), -U.carry t (fun j => N.op j (w j)) r) -
       ∫ r in (s:ℝ)..(t:ℝ), -U.carry t (fun j => N.op j (v j)) r
    rw [h.2 t,k.2 t,intervalIntegral.integral_neg,intervalIntegral.integral_neg]
    abel
  exact funext fun t => (U.correction N).unique_at a b s he t

omit [CompleteSpace E] in
theorem data_bound (x : E) (g : C(I,E)) (s t : I) (hst : s ≤ t) :
    ‖U.data x g (s,t)‖ ≤ U.bound * (‖x‖ + ∫ r in (s:ℝ)..(t:ℝ), ‖g (U.clip r)‖) := by
  change ‖U.op t s x + ∫ r in (s:ℝ)..(t:ℝ), U.carry t g r‖ ≤ _
  rw [mul_add,← intervalIntegral.integral_const_mul]
  refine (norm_add_le _ _).trans (add_le_add (((U.op t s).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (U.estimate t s) (norm_nonneg _))) ?_)
  apply intervalIntegral.norm_integral_le_of_norm_le (show (s:ℝ) ≤ t from hst)
  · refine Eventually.of_forall fun r _ => ?_
    exact ((U.op t (U.clip r)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (U.estimate _ _) (norm_nonneg _))
  · exact (continuous_const.mul (g.continuous.comp U.clip_continuous).norm).intervalIntegrable _ _

/-- The integral of the source norm in (4.5) is over [s,t] only. -/
theorem linearized_source_estimate (x : E) (g : C(I,E)) (s t : I) (hst : s ≤ t) :
    ‖U.run N x g (s,t)‖ ≤ (Real.exp (U.bound*N.bound*S)*U.bound) *
      (‖x‖ + ∫ r in (s:ℝ)..(t:ℝ), ‖g (U.clip r)‖) := by
  have hk := U.nonneg
  have hb := N.nonneg
  have h : (s:ℝ) ≤ t := hst
  rw [mul_assoc]
  refine ((U.correction N).solve_bound (U.data x g) s t (B := U.bound *
    (‖x‖ + ∫ r in (s:ℝ)..(t:ℝ), ‖g (U.clip r)‖)) ?_).trans ?_
  · intro r hr
    rw [uIcc_of_le h] at hr
    exact (U.data_bound x g s r hr.1).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (.of_forall fun _ => norm_nonneg _) ((g.continuous.comp U.clip_continuous).norm.intervalIntegrable _ _))) hk)
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (length_le s t) (mul_nonneg hk hb))) (mul_nonneg hk (add_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg h (fun _ _ => norm_nonneg _))))


end Kernel
end Planar.Linearised
