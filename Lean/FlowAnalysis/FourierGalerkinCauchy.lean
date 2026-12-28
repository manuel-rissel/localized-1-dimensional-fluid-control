module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinResidual
public import FlowAnalysis.SmoothForcedStabilityUniform

@[expose] public section

/-!
# Uniform L2 Cauchy convergence from the actual Galerkin residuals

The initial data, uniform H3 estimate, and residual tails below all concern
the actual finite Fourier solutions. Their physical equation is supplied by
the finite ODE. The stability theorem therefore gives a uniform Cauchy
criterion without a second assumed PDE or a compactness choice.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinCauchy

open Set Filter FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinEvolution FourierGalerkinResidual
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

theorem uniform_cauchy_of_residual_cauchy {ν T M : ℝ}
    (hν : 0 ≤ ν) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (S : ℕ → Finset Frequency) (u : ∀ n, ℝ → Space (S n)) (f : ℝ → SmoothField)
    (heq : ∀ n t, t ∈ Icc 0 T → HasDerivWithinAt (u n)
      (physicalRhs (S n) ν (fun q => (realize 0 (f q)).val) t (u n t)) (Icc 0 T) t)
    (hH3 : ∀ n t, t ∈ Ioo 0 T → ‖realize 3 (field (S n) (u n t))‖ ≤ M)
    (hinit : CauchySeq (fun n => (u n 0).val))
    (hres : UniformCauchySeqOn
      (fun n t => (realize 0 (residual (S n) (u n t) (f t))).val) atTop (Icc 0 T)) :
    UniformCauchySeqOn (fun n t => (u n t).val) atTop (Icc 0 T) := by
  have hforcing : UniformCauchySeqOn
      (fun n t => (realize 0 (f t + residual (S n) (u n t) (f t))).val)
      atTop (Icc 0 T) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hres ε hε
    refine ⟨N, fun m hm n hn t ht => ?_⟩
    rw [map_add, map_add]
    change dist ((realize 0 (f t)).val +
      (realize 0 (residual (S m) (u m t) (f t))).val)
      ((realize 0 (f t)).val + (realize 0 (residual (S n) (u n t) (f t))).val) < ε
    simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using hN m hm n hn t ht
  have h := SmoothForcedStability.uniform_cauchy_of_H3 hν hT hM
    (fun n t => field (S n) (u n t))
    (fun n t => f t + residual (S n) (u n t) (f t))
    (fun n => continuousOn_physical (S n) 0 ν f (heq n))
    (fun n t _ => field_divergence (S n) (u n t))
    (fun n t ht => hasDerivAt_physical (S n) 0 ν f ht (heq n t ⟨ht.1.le, ht.2.le⟩))
    hH3 (by simpa only [field_underlying] using hinit) hforcing
  simpa only [field_underlying] using h

/-- Vanishing actual residual tails and the Galerkin H3 bound imply a
uniform L2 Cauchy sequence of the finite ODE solutions. -/
theorem uniform_cauchy_of_residual_tendsto_zero {ν T M : ℝ}
    (hν : 0 ≤ ν) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (S : ℕ → Finset Frequency) (u : ∀ n, ℝ → Space (S n)) (f : ℝ → SmoothField)
    (heq : ∀ n t, t ∈ Icc 0 T → HasDerivWithinAt (u n)
      (physicalRhs (S n) ν (fun q => (realize 0 (f q)).val) t (u n t)) (Icc 0 T) t)
    (hH3 : ∀ n t, t ∈ Ioo 0 T → ‖realize 3 (field (S n) (u n t))‖ ≤ M)
    (hinit : CauchySeq (fun n => (u n 0).val))
    (hres : TendstoUniformlyOn
      (fun n t => (realize 0 (residual (S n) (u n t) (f t))).val)
      (fun _ => (0 : TorusL2)) atTop (Icc 0 T)) :
    UniformCauchySeqOn (fun n t => (u n t).val) atTop (Icc 0 T) :=
  uniform_cauchy_of_residual_cauchy hν hT hM S u f heq hH3 hinit hres.uniformCauchySeqOn

end FlowAnalysis.FourierGalerkinCauchy
