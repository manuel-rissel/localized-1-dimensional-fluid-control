module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusData.Limits
public import Planar.Extras.TorusData.Inputs
public import Planar.Extras.TorusData.Bounds

/-! # Smooth references with convergent data -/

@[expose] public noncomputable section
namespace Planar.Extras.TorusData

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev PhysicalForcedReference PhysicalObservations EnergyApproximation
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

open PhysicalSobolevLowering

variable {m j k : ℕ} {ν b T : ℝ} {x : L2} {f u : ℝ → L2}

/-- A single sequence with convergent data at order m gives the reference
data at each requested order j. Only smooth forces are lowered here. -/
theorem reference_data (hj : j ≤ m) (hν : 0 < ν) (hT : 0 < T) (hk : MemHs k x)
    (hf : MemL2Hs (m-1) T f) (hu : Solution ν T x f u)
    (v : ℕ → Reference (ν / period^2) T)
    (hx : Tendsto (fun n => hsNorm k (velocity (v n) 0 - x)) atTop (𝓝 0))
    (hg : Tendsto (fun n => ∫ t in Icc 0 T,
      hsNorm (m-1) (drive (v n) t - f t) ^ 2) atTop (𝓝 0)) :
    ∃ d : DelayedBounds.Data j ν T x f u, d.v = v ∧
      CauchySeq (fun n => realize k ((d.v n).state 0)) := by
  obtain ⟨hx', hc⟩ := initial_limit hk (fun n => (v n).state 0) hx
  have hg' := drive_limit hf v hg
  have he := EnergyComparison.approximation hν hT (memLp_data hf) hu v hx' hg'
  obtain ⟨hC, B, hB⟩ := ForceDensity.normalized_bounds hf (fun n => (v n).force) hg
  have hl : j-1 ≤ m-1 := Nat.sub_le_sub_right hj 1
  have ht (n r : ℕ) := (field_contDiff (v n).force r).continuous
  refine ⟨⟨v, hx', hg', he, ?_, B, ?_⟩, rfl, hc⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := hC ε hε
    refine ⟨N, fun n hn i hi => lt_of_le_of_lt ?_ (hN n hn i hi)⟩
    exact integral_mono ((((ht n _).sub (ht i _)).norm.pow 2).integrableOn_Icc)
      ((((ht n _).sub (ht i _)).norm.pow 2).integrableOn_Icc)
      (fun _ => pow_le_pow_left₀ (norm_nonneg _) (norm_realize_sub_le _ _ hl _ _) 2)
  · intro n
    refine le_trans ?_ (hB n)
    refine integral_mono (((ht n _).norm.pow 2).integrableOn_Icc)
      (((ht n _).norm.pow 2).integrableOn_Icc) (fun t => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    simpa only [lowerNat_realize] using
      lowerNat_norm_le _ _ hl (realize (m-1) (field (v n).force t))

/-- The zero-order assertion, with the H¹ space-time estimate already
present in the physical energy comparison. -/
theorem energy_limit (hν : 0 < ν) (hT : 0 < T) (hb : 0 ≤ b)
    (hf : MemL2Hs 0 T f) (hu : Solution ν T x f u)
    (d : DelayedBounds.Data 0 ν T x f u) :
    StrongOn 0 b T u ∧ Stable 0 b T (fun n => velocity (d.v n)) u := by
  have hsub : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  have h := ForcedEnergyEstimate.reference_cauchy (div_pos hν (sq_pos_of_pos period_pos)) hT
    d.v (initial_cauchy (fun n => (d.v n).state 0) d.initial)
    (force_cauchy (memLp_data hf) (fun n => (d.v n).force) d.drives)
  refine physical_limit hb d.v d.energy ?_ ⟨ae_restrict_of_ae_restrict_of_subset hsub
    hu.energy_class.2.1, IntegrableOn.mono_set hu.energy_class.2.2 hsub⟩ ?_
  · apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn i hi t ht => ?_⟩
    rw [dist_eq_norm]
    have hz (w : TorusSobolev.Sobolev ((0 : ℕ) : ℝ)) : ‖w‖ = ‖w.val‖ := by
      revert w
      rw [Nat.cast_zero]
      exact SobolevScale.norm_zero_eq_underlying
    rw [hz]
    exact (hN n hn i hi t (hsub ht)).1
  · intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn i hi => lt_of_le_of_lt ?_ (hN n hn i hi 0 ⟨le_rfl, hT.le⟩).2⟩
    have hc := (((d.v n).state_continuousOn 1).sub ((d.v i).state_continuousOn 1)).norm.pow 2
    exact setIntegral_mono_set (hc.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)

end Planar.Extras.TorusData
