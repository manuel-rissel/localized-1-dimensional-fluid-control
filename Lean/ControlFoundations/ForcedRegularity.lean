module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DelayedBounds
public import ControlFoundations.ForcedHighCauchy
public import ControlFoundations.ForcedPhase

/-!
# Smoothing after every positive delay, with the full prescribed force

At a time in the first half of each positive delay the differences are
small at order m in the integrated sense. The order-m stability estimate
gives uniform convergence from then on. The extra spatial derivative in
the time integral follows by lower semicontinuity.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DelayedBounds

open Set Filter MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev PhysicalForcedReference EnergyApproximation ForcedEvolution
open PhysicalPhaseSpace
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2} {m r : ℕ}

theorem Data.uniform (d : Data m ν T x f u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) (hm : 2 ≤ m) {b : ℝ} (hb : b ∈ Ioc 0 T) :
    UniformCauchySeqOn (fun n t => realize m ((d.v n).state t)) atTop (Icc b T) := by
  have ha : b/2 ∈ Ioc (0:ℝ) T := ⟨half_pos hb.1,(half_lt_self hb.1).le.trans hb.2⟩
  obtain ⟨B,_,hB⟩ := d.bounds hν (by omega) ha
  have h := ForcedHighCauchy.reference_cauchy_after m hm
    (div_pos hν (sq_pos_of_pos period_pos)) ha.1.le (half_lt_self hb.1) hb.2 d.v
    (fun n t ht => Real.le_sqrt_of_sq_le ((hB n).1 t ht))
    (d.integrated_cauchy hν hf (by omega) ha hb.2) d.cauchy
  simpa only [Metric.uniformCauchySeqOn_iff,dist_eq_norm] using h

theorem Data.continuous_phase (d : Data m ν T x f u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) (hm : 2 ≤ m) {b : ℝ} (hb : b ∈ Ioc 0 T) :
    ∃ w : ℝ → phase m, ContinuousOn w (Icc b T) ∧
      ∀ t ∈ Icc b T, realization m (w t).val = u t := by
  let : CompleteSpace (TorusSobolev.Sobolev (m:ℝ)) :=
    TorusSobolev.completeSpace_of_nonneg (Nat.cast_nonneg m)
  let W := fun t => limUnder atTop (fun n => realize m ((d.v n).state t))
  have hc := d.uniform hν hf hm hb
  have hw : TendstoUniformlyOn (fun n t => realize m ((d.v n).state t)) W atTop (Icc b T) :=
    hc.tendstoUniformlyOn_of_tendsto fun t ht => (hc.cauchySeq ht).tendsto_limUnder
  have hwc := hw.continuousOn (Eventually.of_forall fun n =>
    ((d.v n).state_continuousOn m).mono (Icc_subset_Icc_left hb.1.le)).frequently
  have hs : ∀ t ∈ Icc b T, W t ∈ phase m := by
    intro t ht
    apply (smoothStates m).isClosed_topologicalClosure.mem_of_tendsto (hw.tendsto_at ht)
    exact Eventually.of_forall fun n => (smoothStates m).le_topologicalClosure
      ((d.v n).state_mem_smoothStates m (Icc_subset_Icc_left hb.1.le ht))
  let w : ℝ → phase m := fun t => if h : t ∈ Icc b T then ⟨W t,hs t h⟩ else 0
  have he : EqOn (fun t => (w t).val) W (Icc b T) := fun t ht => by simp only [w,dite_eq_left ht]
  refine ⟨w,Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hwc.congr he),?_⟩
  intro t ht
  rw [show (w t).val = W t from he ht]
  exact tendsto_nhds_unique_of_eventuallyEq
    (((realization m).continuous.tendsto _).comp (hw.tendsto_at ht))
    (d.energy.tendsto_at (Icc_subset_Icc_left hb.1.le ht))
    (Eventually.of_forall fun n => realization_realize _ _)

def Regular (m : ℕ) (T : ℝ) (u : ℝ → L2) : Prop :=
  ∀ b ∈ Ioc (0:ℝ) T,
    (∃ w : ℝ → PeriodRealSobolev.Space period_pos (m:ℝ),
      ContinuousOn w (Icc b T) ∧ ∀ t ∈ Icc b T, (w t).val = u t) ∧
    (∀ᵐ t ∂volume.restrict (Icc b T), MemHs (m+1) (u t)) ∧
    IntegrableOn (fun t => hsNorm (m+1) (u t) ^ 2) (Icc b T)

theorem regular_solution (hν : 0 < ν) (hT : 0 < T)
    (hf : PrescribedForce r T f) (hx : Velocity x) :
    ∃ u : ℝ → L2, Solution ν T x f u ∧ Regular (max 2 r) T u := by
  obtain ⟨u,hu,⟨d⟩⟩ := construct hν hT hf hx
  refine ⟨u,hu,fun b hb => ⟨?_,d.higher hν (by omega) hb⟩⟩
  obtain ⟨w,hw,he,_⟩ := SobolevLimit.complete (max 2 r) hb.1.le (fun n => (d.v n).state)
    (fun n => ((d.v n).state_continuousOn _).mono (Icc_subset_Icc_left hb.1.le))
    (d.uniform hν (memLp_data hf.1) (le_max_left _ _) hb) d.energy
  exact ⟨w,hw,he⟩

end ControlFoundations.DelayedBounds
