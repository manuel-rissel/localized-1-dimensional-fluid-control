module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusData.References
public import Planar.Extras.TorusData.Dissipation

/-! # Two-norm approximation of an arbitrary energy solution -/

@[expose] public noncomputable section
namespace Planar.Extras.TorusData

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev PhysicalForcedReference PhysicalObservations EnergyApproximation
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {m j k : ℕ} {ν b T : ℝ} {x : L2} {f u : ℝ → L2}

/-- For positive orders, use the uniform bound to make the nonlinear
residual small in the integrated difference estimate. -/
theorem positive_order_limit (hj : 1 ≤ j) (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hf : MemL2Hs 0 T f) (d : DelayedBounds.Data j ν T x f u)
    (hk : 0 < b ∨ CauchySeq (fun n => realize j ((d.v n).state 0))) :
    StrongOn j b T u ∧ Stable j b T (fun n => velocity (d.v n)) u := by
  obtain ⟨⟨B, _, hB⟩, hc⟩ := strong_bounds hj hν hT hb hf d hk
  have h := SobolevLimit.fatou (j+1) hb.1 (fun n => (d.v n).state)
    (fun n => ((d.v n).state_continuousOn _).mono (Icc_subset_Icc_left hb.1))
    d.energy (B := B) (fun n => (hB n).2)
  refine physical_limit hb.1 d.v d.energy hc ⟨h.1, h.2.1⟩ ?_
  exact dissipation_cauchy hj (div_pos hν (sq_pos_of_pos period_pos)) hb d.v hB
    (by simpa only [Metric.uniformCauchySeqOn_iff, dist_eq_norm] using hc) d.cauchy

/-- Every convergent smooth approximation works. The initial order k can
be zero at any positive delay, while b = 0 uses k = j. -/
theorem reference_limit (hj : j ≤ m) (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hstart : 0 < b ∨ k = j) (hk : MemHs k x) (hf : MemL2Hs (m-1) T f)
    (hu : Solution ν T x f u) (v : ℕ → Reference (ν / period^2) T)
    (hx : Tendsto (fun n => hsNorm k (velocity (v n) 0 - x)) atTop (𝓝 0))
    (hg : Tendsto (fun n => ∫ t in Icc 0 T,
      hsNorm (m-1) (drive (v n) t - f t) ^ 2) atTop (𝓝 0)) :
    StrongOn j b T u ∧ Stable j b T (fun n => velocity (v n)) u := by
  obtain ⟨d, hd, hc⟩ := reference_data hj hν hT hk hf hu v hx hg
  rw [← hd]
  by_cases hz : j = 0
  · subst j
    exact energy_limit hν hT hb.1 (force_zero hf) hu d
  refine positive_order_limit (Nat.one_le_iff_ne_zero.mpr hz) hν hT hb (force_zero hf) d ?_
  exact hstart.imp_right fun h => by subst k; exact hc

/-- Approximate a given solution simultaneously in the two input and
two output norms. The reference uses the normalized viscosity. -/
theorem select_reference (hj : j ≤ m) (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hstart : 0 < b ∨ k = j) (hk : MemHs k x) (hd : Data m T x f)
    (hu : Solution ν T x f u) {ε : ℝ} (hε : 0 < ε) :
    StrongOn j b T u ∧ ∃ w : Reference (ν / period^2) T,
      hsNorm k (velocity w 0 - x) < ε ∧
      (∫ t in Icc 0 T, hsNorm (m-1) (drive w t - f t) ^ 2) < ε ∧
      (∀ t ∈ Icc b T, hsNorm j (velocity w t - u t) < ε) ∧
      (∫ t in Icc b T, hsNorm (j+1) (velocity w t - u t) ^ 2) < ε := by
  obtain ⟨v, hx, hg⟩ := smooth_inputs hν hT hd.1 hk hd.2.1 hd.2.2
  obtain ⟨hs, hv, hi⟩ := reference_limit hj hν hT hb hstart hk hd.2.1 hu v hx hg
  refine ⟨hs, ?_⟩
  obtain ⟨n, hn⟩ := ((hx.eventually (gt_mem_nhds hε)).and
    ((hg.eventually (gt_mem_nhds hε)).and ((hv ε hε).and
      (hi.eventually (gt_mem_nhds hε))))).exists
  exact ⟨v n, hn⟩

/-- Strong regularity at every available order on the entire closed
interval for strong data, and from any positive time for energy data. -/
theorem strong_solution (hj : j ≤ m) (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hd : Data m T x f) (hu : Solution ν T x f u) (hs : 0 < b ∨ MemHs j x) :
    StrongOn j b T u := by
  rcases hs with hp | hk
  · exact (select_reference hj hν hT hb (.inl hp) (SobolevNorm.memHs_zero x) hd hu zero_lt_one).1
  · exact (select_reference hj hν hT hb (.inr rfl) hk hd hu zero_lt_one).1

end Planar.Extras.TorusData
