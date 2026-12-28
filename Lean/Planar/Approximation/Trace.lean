module

public import Planar.Approximation.Signals

/-! # Intrinsic arclength expressions for a finite family -/

@[expose] public noncomputable section
namespace Planar.Approximation
open Set
open scoped ContDiff

variable {ι Q : Type} [Fintype ι] [TopologicalSpace Q] {a b : ℝ}
  {α : Q → ι → ℝ → ℝ} {q : ι → ℝ → ℝ}

def trace (α : Q → ι → ℝ → ℝ) (q : ι → ℝ → ℝ) (a : ℝ) (p : Q × ℝ) (s : ℝ) :=
  ∑ i, α p.1 i (a+p.2) * q i s

namespace Signals

omit [TopologicalSpace Q] in
theorem integral_trace (hq : ∀ i, ContDiff ℝ ∞ (q i)) {L : ℝ}
    (hb : ∀ i, (∫ s in (0:ℝ)..L, q i s) = 0)
    (α : Q → ι → ℝ → ℝ) (a : ℝ) (p : Q × ℝ) :
    (∫ s in (0:ℝ)..L, trace α q a p s) = 0 := by
  unfold trace
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (fun s => α p.1 i (a+p.2) * q i s) from
      continuous_const.mul (hq i).continuous).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,hb,mul_zero,Finset.sum_const_zero]

omit [TopologicalSpace Q] in
theorem smooth_trace (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (α : Q → ι → ℝ → ℝ) (a : ℝ) (p : Q × ℝ) :
    ContDiff ℝ ∞ (trace α q a p) :=
  ContDiff.sum (fun i _ => contDiff_const.mul (hq i))

variable (h : Signals a b α)
include h

theorem joint_trace (hq : ∀ i, ContDiff ℝ ∞ (q i)) :
    Continuous (fun z : (Q × ℝ) × ℝ => trace α q a z.1 z.2) :=
  continuous_finsetSum _ fun i _ => ((h.value i).comp
    (continuous_fst.fst.prodMk (continuous_const.add continuous_fst.snd))).mul
      ((hq i).continuous.comp continuous_snd)

theorem spatial_trace (hq : ∀ i, ContDiff ℝ ∞ (q i)) :
    Continuous (fun z : (Q × ℝ) × ℝ => deriv (trace α q a z.1) z.2) := by
  have hd (p : Q × ℝ) (s : ℝ) :
      deriv (trace α q a p) s = ∑ i, α p.1 i (a+p.2) * deriv (q i) s := by
    apply HasDerivAt.deriv
    unfold trace
    apply HasDerivAt.fun_sum
    intro i _
    exact ((hq i).differentiable (by simp) s).hasDerivAt.const_mul _
  simp_rw [hd]
  exact continuous_finsetSum _ fun i _ => ((h.value i).comp
    (continuous_fst.fst.prodMk (continuous_const.add continuous_fst.snd))).mul
      (((hq i).continuous_deriv (by simp)).comp continuous_snd)

theorem temporal_trace (hq : ∀ i, ContDiff ℝ ∞ (q i)) :
    (∀ p s, Differentiable ℝ (fun r => trace α q a (p,r) s)) ∧
    Continuous (fun z : (Q × ℝ) × ℝ => deriv (fun r => trace α q a (z.1.1,r) z.2) z.1.2) := by
  have hd (p : Q) (s t : ℝ) : HasDerivAt (fun r => trace α q a (p,r) s)
      (∑ i, deriv (α p i) (a+t) * q i s) t := by
    unfold trace
    apply HasDerivAt.fun_sum
    intro i _
    exact ((((h.smooth p i).differentiable (by simp) (a+t)).hasDerivAt).comp_const_add a t).mul_const _
  refine ⟨fun p s t => (hd p s t).differentiableAt,?_⟩
  simp_rw [fun p s t => (hd p s t).deriv]
  exact continuous_finsetSum _ fun i _ => ((h.slope i).comp
    (continuous_fst.fst.prodMk (continuous_const.add continuous_fst.snd))).mul
      ((hq i).continuous.comp continuous_snd)

end Signals
end Planar.Approximation
