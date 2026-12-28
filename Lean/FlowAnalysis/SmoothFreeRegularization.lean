module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GalerkinSmoothExistence
public import FlowAnalysis.FourierGalerkinFreeRegularization
public import FlowAnalysis.SmoothEvolutionUniqueness

@[expose] public section

/-! Positive-time smooth-flow bounds depending only on the initial L2 norm. -/

noncomputable section

namespace FlowAnalysis.SmoothFreeRegularization

open Set Filter TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinEvolution FourierGalerkinSmoothBounds
open SobolevFourierTail GalerkinSmoothExistence
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
attribute [local instance] FourierGalerkinSobolevBase.fastModule
  FourierGalerkinSobolevBase.fastNormed FourierGalerkinSobolevBase.fastMulAction
  FourierGalerkinSobolevBase.fastDistribMulAction

theorem rhs_zero (m : ℕ) (ν : ℝ) (v : SmoothField) :
    PhysicalControlReachability.rhs m ν v 0 = SmoothFreeEvolution.rhs m ν v := by
  rw [PhysicalDriftLipschitz.forced_rhs_eq, map_zero, map_zero, add_zero]

set_option maxHeartbeats 800000 in
/-- The constants precede the smooth initial field. They use no norm of
that field above L2, and apply to any genuine smooth free evolution. -/
theorem delayed_bound {ν : ℝ} (hν : 0 < ν) (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : SmoothField,
      (∀ p, PhysicalStress.divergence (v : ℝ × ℝ → ℝ × ℝ) p = 0) →
      ‖realize 0 v‖ ^ 2 ≤ R →
      ∀ t ∈ Icc a b, ‖realize m (D.curve v t)‖ ^ 2 ≤ K := by
  obtain ⟨K, hK, hGalerkin⟩ :=
    FourierGalerkinFreeRegularization.exists_uniform_bounds ν hν 0 b R hR m a ha hab
  refine ⟨K, hK, fun v hv hvR => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨w, hw₀, hwd, hwe, u, hu₀, hue, hwlim⟩ :=
    exists_smooth_solution_with_limit hν hb (fun _ => (0 : SmoothField))
      (fun _ => continuous_const) v hv
  have hufree (N : ℕ) : ∀ t ∈ Icc 0 b,
      HasDerivWithinAt (u N) (physicalRhs (box N) ν 0 t (u N t)) (Icc 0 b) t := by
    have hz : (realize 0 (0 : SmoothField)).val = (0 : TorusFourier.TorusL2) := by
      rw [(realize 0).map_zero]
      rfl
    simpa only [FourierGalerkinUniformBounds.Solves, hz, Pi.zero_def] using hue N
  have huR (N : ℕ) : ‖u N 0‖ ^ 2 ≤ R := by
    have h := initial_norm_le (box N) v hv 0
    rw [FourierGalerkinUniformBounds.norm_realize_zero] at h
    rw [hu₀ N]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hvR
  have hcompare : ∀ t ∈ Icc 0 b, w t = D.curve v t := by
    apply SmoothEvolutionUniqueness.curve_eq_on_interval hν.le w (D.curve v) (fun _ => 0) ∅
    · exact fun t ht => (hwe 0 t ht).continuousWithinAt
    · exact SmoothFreeEvolution.continuousOn_interval D 0 v hv b
    · exact SmoothFreeEvolution.continuousOn_interval D 3 v hv b
    · exact fun t ht _ => hwd t (mem_Icc_of_Ioo ht)
    · exact fun t _ _ => D.divergence v hv t
    · exact fun t ht _ => (hwe 0 t (mem_Icc_of_Ioo ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    · intro t ht _
      rw [rhs_zero]
      exact D.hasDerivAt v hv 0 t ht.1.le
    · rw [hw₀, D.initial]
  intro t ht
  have ht₀ : t ∈ Icc 0 b := ⟨ha.le.trans ht.1, ht.2⟩
  rw [← hcompare t ht₀]
  exact le_of_tendsto (((hwlim m).tendsto_at ht₀).norm.pow 2)
    (Eventually.of_forall (fun N => (hGalerkin (box N) (u N) (hufree N) (huR N)).1 t ht))

end FlowAnalysis.SmoothFreeRegularization
