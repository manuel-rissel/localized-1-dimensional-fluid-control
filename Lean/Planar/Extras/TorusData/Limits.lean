module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusData.Basic
public import Planar.Extras.TorusData.Differences

/-! # Convergence in the physical Sobolev norms -/

@[expose] public noncomputable section
namespace Planar.Extras.TorusData

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev PhysicalForcedReference PhysicalObservations EnergyApproximation
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {j r : ℕ} {ν T b : ℝ} {u w : ℝ → L2}

/-- Both terms of a strong difference have the required order. -/
theorem StrongOn.square (hu : StrongOn j b T u) :
    Square (j+1) (volume.restrict (Icc b T)) u :=
  ⟨hu.continuous.aestronglyMeasurable measurableSet_Icc, hu.2⟩

theorem StrongOn.difference (hu : StrongOn j b T u) (hw : StrongOn j b T w) :
    (∀ t ∈ Icc b T, MemHs j (u t - w t)) ∧
    Square (j+1) (volume.restrict (Icc b T)) (fun t => u t - w t) :=
  ⟨fun _ ht => mem_sub (hu.mem ht) (hw.mem ht), hu.square.sub hw.square⟩

/-- Smooth reference paths have the stated regularity on every closed subinterval. -/
theorem reference_strong (j : ℕ) (hb : 0 ≤ b) (v : Reference (ν / period^2) T) :
    StrongOn j b T (velocity v) := by
  have hc (r : ℕ) := (v.state_continuousOn r).mono
    (show Icc b T ⊆ Icc 0 T from Icc_subset_Icc_left hb)
  refine ⟨⟨fun t => PeriodRealSobolev.rescale period_pos (j:ℝ) (realize j (v.state t)),
    (PeriodRealSobolev.rescale period_pos (j:ℝ)).continuous.comp_continuousOn (hc j),
    fun t _ => realization_realize j _⟩, Eventually.of_forall fun _ => mem_physical _ _, ?_⟩
  simp only [velocity, SobolevLimit.hsNorm_physical]
  exact ((continuousOn_const.mul (hc _).norm).pow 2).integrableOn_compact isCompact_Icc

/-- Cauchy control in the integrated norm passes to the physical difference
by applying Fatou to a fixed reference minus a tail of the sequence. -/
theorem integrated_limit (r : ℕ) (hb : 0 ≤ b) (v : ℕ → Reference (ν / period^2) T)
    (he : TendstoUniformlyOn (fun n => velocity (v n)) u atTop (Icc 0 T))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ t in Icc b T, ‖realize r ((v n).state t) - realize r ((v k).state t)‖ ^ 2) < ε) :
    Tendsto (fun n => ∫ t in Icc b T, hsNorm r (velocity (v n) t - u t) ^ 2) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < period ^ 4 := pow_pos period_pos _
  obtain ⟨N, hN⟩ := hc _ (div_pos (half_pos hε) hp)
  filter_upwards [eventually_ge_atTop N] with n hn
  let W := fun (k : ℕ) t => (v n).state t - (v (k+N)).state t
  have hW : ∀ k, ContinuousOn (fun t => realize r (W k t)) (Icc b T) := by
    intro k
    simp only [W, map_sub]
    exact (((v n).state_continuousOn r).sub ((v (k+N)).state_continuousOn r)).mono
      (Icc_subset_Icc_left hb)
  have hw : TendstoUniformlyOn (fun k t => physical (W k t))
      (fun t => velocity (v n) t - u t) atTop (Icc 0 T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [(tendsto_add_atTop_nat N).eventually
      (Metric.tendstoUniformlyOn_iff.mp he δ hδ)] with k hk t ht
    rw [show physical (W k t) = velocity (v n) t - velocity (v (k+N)) t from
      physical_sub _ _, dist_sub_left]
    exact hk t ht
  have hi (k : ℕ) : (∫ t in Icc b T, ‖realize r (W k t)‖ ^ 2) ≤ ε/2 / period^4 := by
    simp only [W, map_sub]
    exact (hN n hn (k+N) (Nat.le_add_left _ _)).le
  have h := (SobolevLimit.fatou r hb W hW hw hi).2.2
  rw [mul_div_cancel₀ _ hp.ne'] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact h.trans_lt (half_lt_self hε)

/-- The two convergence statements use the very same sequence and limit. -/
theorem physical_limit (hb : 0 ≤ b) (v : ℕ → Reference (ν / period^2) T)
    (he : TendstoUniformlyOn (fun n => velocity (v n)) u atTop (Icc 0 T))
    (hc : UniformCauchySeqOn (fun n t => realize j ((v n).state t)) atTop (Icc b T))
    (hh : (∀ᵐ t ∂volume.restrict (Icc b T), MemHs (j+1) (u t)) ∧
      IntegrableOn (fun t => hsNorm (j+1) (u t) ^ 2) (Icc b T))
    (hi : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ t in Icc b T, ‖realize (j+1) ((v n).state t) -
        realize (j+1) ((v k).state t)‖ ^ 2) < ε) :
    StrongOn j b T u ∧ Stable j b T (fun n => velocity (v n)) u := by
  obtain ⟨z, hz, heq, hlim⟩ := SobolevLimit.complete j hb (fun n => (v n).state)
    (fun n => ((v n).state_continuousOn _).mono (Icc_subset_Icc_left hb)) hc he
  refine ⟨⟨⟨z, hz, heq⟩, hh⟩, ?_, integrated_limit _ hb v he hi⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim _ (div_pos hε period_pos)] with n hn t ht
  let y := PeriodRealSobolev.rescale period_pos (j:ℝ) (realize j ((v n).state t))
  have hy : y.val = velocity (v n) t := realization_realize _ _
  rw [← heq t ht, ← hy]
  change hsNorm j (y - z t).val < ε
  rw [ForceBochner.norm_eq, mul_comm, ← lt_div_iff₀ period_pos, ← dist_eq_norm_sub']
  exact hn t ht

end Planar.Extras.TorusData
