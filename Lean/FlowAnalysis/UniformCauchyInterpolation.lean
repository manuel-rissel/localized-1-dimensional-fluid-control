module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! A metric interpolation criterion for uniform Cauchy convergence. -/

noncomputable section

namespace FlowAnalysis.UniformCauchyInterpolation

open Set Filter
open scoped Topology

theorem of_sq_dist_le {α E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {A : Set α} {C : ℝ} (hC : 0 ≤ C) (u : ℕ → α → E) (v : ℕ → α → F)
    (hv : UniformCauchySeqOn v atTop A)
    (hinter : ∀ n k x, x ∈ A → dist (u n x) (u k x) ^ 2 ≤ dist (v n x) (v k x) * C) :
    UniformCauchySeqOn u atTop A := by
  rw [Metric.uniformCauchySeqOn_iff] at hv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hv (ε ^ 2 / (C + 1)) (by positivity)
  refine ⟨N, fun n hn k hk x hx => ?_⟩
  have hsq : dist (u n x) (u k x) ^ 2 < ε ^ 2 := by
    calc
      _ ≤ dist (v n x) (v k x) * C := hinter n k x hx
      _ ≤ dist (v n x) (v k x) * (C + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
      _ < _ := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp (hN n hn k hk x hx)
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp hsq

end FlowAnalysis.UniformCauchyInterpolation
