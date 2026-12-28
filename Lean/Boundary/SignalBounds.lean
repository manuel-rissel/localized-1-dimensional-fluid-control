module
public import Boundary.SplitSignal
public import Boundary.SwitchedScalar
public import Boundary.VorticityLift

/-!
# A common bound for the lifted and transported signals

A closed ball of parameters and the fixed support rectangle form a
compact set. The resulting amplitude bound controls both prescriptions
of the incoming vorticity for each fixed number of cycles.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Metric Characteristics

theorem signal_bounds {Ω Γ : Set Plane} (c : Chart Ω Γ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E →ᵃ[ℝ] (Plane → ℝ)} {S : ℝ}
    (hc : Continuous (fun p : E × Plane => a p.1 p.2))
    (hs : ∀ p, tsupport (a p) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (l : VorticityLift c) (n : ℕ) (r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ closedBall (0 : E) r,
      (∀ t y, |incoming (a p) S n t * l.ζ y| ≤ M) ∧
      (∀ t z, |Switched.value c (a p) t z| ≤ M) := by
  let K : Set Plane := Icc 0 S ×ˢ Icc (1/2) (3/4)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) r).prod hk).exists_bound_of_continuousOn
    hc.continuousOn
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨D, hD⟩ := l.compact.exists_bound_of_continuous l.smooth.continuous
  obtain ⟨F, hF⟩ := GatePair.trace_compact.exists_bound_of_continuous GatePair.trace_smooth.continuous
  have hd := (norm_nonneg _).trans (hD (0,0))
  have hf := (norm_nonneg _).trans (hF 0)
  have hl := c.L_pos
  refine ⟨max (n * B * D) (F / c.L * B), le_max_of_le_left (by positivity), ?_⟩
  intro p hp
  have ha (z : Plane) : |a p z| ≤ B := by
    by_cases hz : a p z = 0
    · rw [hz, abs_zero]
      exact hB
    have hm : z ∈ K :=
      Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hs p (subset_tsupport _ hz))
    rw [← Real.norm_eq_abs]
    exact (hC (p,z) ⟨hp,hm⟩).trans (le_max_left _ _)
  constructor
  · intro t y
    have hi : |incoming (a p) S n t| ≤ n * B := by
      unfold incoming stitch
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum (fun j _ => ha _)).trans_eq (by simp)
    rw [abs_mul]
    exact le_max_of_le_left (mul_le_mul hi (by simpa using hD y) (abs_nonneg _) (by positivity))
  · intro t z
    rw [Switched.value, inletCurl, abs_mul, abs_div, abs_of_pos hl]
    exact le_max_of_le_right (mul_le_mul
      (div_le_div_of_nonneg_right (by simpa using hF z.1) hl.le)
      (ha _) (abs_nonneg _) (by positivity))

end LocalizedBoundary
