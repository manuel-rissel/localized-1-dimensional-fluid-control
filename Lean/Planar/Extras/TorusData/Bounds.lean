module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusData.Basic
public import ControlFoundations.ForcedEvolution

/-! # Common bounds and uniform convergence of smooth reference sequences -/

@[expose] public noncomputable section
namespace Planar.Extras.TorusData

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev EnergyApproximation ForcedEvolution

attribute [local irreducible] TorusSobolev.HasOrder

/-- After a positive delay the energy convergence suffices. At zero, use
the Cauchy property of the initial traces at the stated Sobolev order.
For order one the stability modulus uses the integrated order-two bound. -/
theorem strong_bounds {j : ℕ} {ν T b : ℝ} {x : L2} {f u : ℝ → L2}
    (hj : 1 ≤ j) (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hf : MemL2Hs 0 T f) (d : DelayedBounds.Data j ν T x f u)
    (hk : 0 < b ∨ CauchySeq (fun n => realize j ((d.v n).state 0))) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      (∀ t ∈ Icc b T, ‖realize j ((d.v n).state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc b T, ‖realize (j+1) ((d.v n).state s)‖ ^ 2) ≤ B) ∧
    UniformCauchySeqOn (fun n t => realize j ((d.v n).state t)) atTop (Icc b T) := by
  by_cases hp : 0 < b
  · have hdel : b ∈ Ioc 0 T := ⟨hp, hb.2⟩
    refine ⟨d.bounds hν hj hdel, ?_⟩
    by_cases he : j = 1
    · subst j
      exact Planar.Periodic.order_one_uniform d hν hf hdel
    exact d.uniform hν (memLp_data hf) (by omega) hdel
  have hx := hk.resolve_left hp
  have he : b = 0 := le_antisymm (le_of_not_gt hp) hb.1
  subst b
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  obtain ⟨M, hM⟩ := hx.isBounded_range.exists_norm_le
  obtain ⟨F, hF⟩ := d.bound
  obtain ⟨B, hB, h⟩ := ForcedHighBounds.high_bounds j hj (T := T) hν' (M^2) F
  have hbnd (n : ℕ) : BoundedPath j B (d.v n) :=
    h (d.v n) 0 hb
      (pow_le_pow_left₀ (norm_nonneg _) (hM _ (mem_range_self n)) 2) (hF n)
  refine ⟨⟨B, hB, hbnd⟩, ?_⟩
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨ρ, hρ, hstable⟩ := stable_bounded hj hν' hT B hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx ρ hρ
  obtain ⟨K, hK⟩ := d.cauchy ρ hρ
  refine ⟨max N K, ?_⟩
  intro n hn k hk' t ht
  have hinit := hN n ((le_max_left _ _).trans hn) k ((le_max_left _ _).trans hk')
  have hforce := hK n ((le_max_right _ _).trans hn) k ((le_max_right _ _).trans hk')
  rw [dist_eq_norm] at hinit ⊢
  exact hstable (d.v n) (d.v k) (hbnd n) (hbnd k) hinit hforce t ht

end Planar.Extras.TorusData
