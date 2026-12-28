module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Endpoint
public import ControlFoundations.OrderOneEstimate
public import ControlFoundations.ForcedRegularity
public import ControlFoundations.EnergyUniquenessLimit
public import ControlFoundations.EnergyPositiveTime

/-!
# Strong solutions with space-time L² data

Use the order-one estimate shared with the pulse construction to obtain
delayed continuity, uniqueness and pressure reconstruction.
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (realization realization_realize)
open ControlFoundations.EnergyApproximation (memLp_data)
open ControlFoundations.ForcedEvolution (phase)
open PhysicalPhaseSpace RealSmoothSobolev
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2}

theorem order_one_uniform (d : DelayedBounds.Data 1 ν T x f u) (hν : 0 < ν)
    (hf : MemL2Hs 0 T f) {b : ℝ} (hb : b ∈ Ioc 0 T) :
    UniformCauchySeqOn (fun n t => realize 1 ((d.v n).state t)) atTop (Icc b T) := by
  have ha : b/2 ∈ Ioc (0:ℝ) T := ⟨half_pos hb.1,(half_lt_self hb.1).le.trans hb.2⟩
  obtain ⟨B,_,hB⟩ := d.bounds hν le_rfl ha
  have h := OrderOne.reference_cauchy_after (M := B)
    (div_pos hν (sq_pos_of_pos period_pos)) ha.1.le (half_lt_self hb.1) hb.2 d.v
    (fun n => (hB n).2) (d.integrated_cauchy hν (memLp_data hf) le_rfl ha hb.2) d.cauchy
  simpa only [Metric.uniformCauchySeqOn_iff,dist_eq_norm] using h

/-- The velocity can be used as a continuous base path in the closed
order-one phase on the final control interval. -/
theorem order_one_continuous_phase (d : DelayedBounds.Data 1 ν T x f u) (hν : 0 < ν)
    (hf : MemL2Hs 0 T f) {b : ℝ} (hb : b ∈ Ioc 0 T) :
    ∃ w : ℝ → phase 1, ContinuousOn w (Icc b T) ∧
      ∀ t ∈ Icc b T, realization 1 (w t).val = u t := by
  let : CompleteSpace (TorusSobolev.Sobolev ((1 : ℕ):ℝ)) :=
    TorusSobolev.completeSpace_of_nonneg (Nat.cast_nonneg (1 : ℕ))
  let W := fun t => limUnder atTop (fun n => realize 1 ((d.v n).state t))
  have hc := order_one_uniform d hν hf hb
  have hw : TendstoUniformlyOn (fun n t => realize 1 ((d.v n).state t)) W atTop (Icc b T) :=
    hc.tendstoUniformlyOn_of_tendsto fun t ht => (hc.cauchySeq ht).tendsto_limUnder
  have hwc := hw.continuousOn (Eventually.of_forall fun n =>
    ((d.v n).state_continuousOn 1).mono (Icc_subset_Icc_left hb.1.le)).frequently
  have hs : ∀ t ∈ Icc b T, W t ∈ phase 1 := by
    intro t ht
    apply (smoothStates 1).isClosed_topologicalClosure.mem_of_tendsto (hw.tendsto_at ht)
    exact Eventually.of_forall fun n => (smoothStates 1).le_topologicalClosure
      ((d.v n).state_mem_smoothStates 1 (Icc_subset_Icc_left hb.1.le ht))
  let w : ℝ → phase 1 := fun t => if h : t ∈ Icc b T then ⟨W t,hs t h⟩ else 0
  have he : EqOn (fun t => (w t).val) W (Icc b T) := fun t ht => by simp only [w,dite_eq_left ht]
  refine ⟨w,Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hwc.congr he),?_⟩
  intro t ht
  rw [show (w t).val = W t from he ht]
  exact tendsto_nhds_unique_of_eventuallyEq
    (((realization 1).continuous.tendsto _).comp (hw.tendsto_at ht))
    (d.energy.tendsto_at (Icc_subset_Icc_left hb.1.le ht))
    (Eventually.of_forall fun n => realization_realize _ _)

/-- Strong delayed regularity with a prescribed space-time L² drive,
without imposing a derivative on that drive. -/
theorem order_one_regular_solution (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)) :
    ∃ u, Solution ν T x f u ∧ DelayedBounds.Regular 1 T u := by
  obtain ⟨u,hu,⟨d⟩⟩ := order_one_data hν hT hx hf hr
  refine ⟨u,hu,fun b hb => ⟨?_,d.higher hν le_rfl hb⟩⟩
  obtain ⟨w,hw,he,_⟩ := SobolevLimit.complete 1 hb.1.le (fun n => (d.v n).state)
    (fun n => ((d.v n).state_continuousOn _).mono (Icc_subset_Icc_left hb.1.le))
    (order_one_uniform d hν hf hb) d.energy
  exact ⟨w,hw,he⟩

theorem controlled_regular_solution (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (W : C(Torus, Registry.Plane)) {α : ℝ → ℝ} (hc : Continuous α) :
    ∃ u, Solution ν T x (fun t => f t + α t • toL2 W) u ∧ DelayedBounds.Regular 1 T u := by
  obtain ⟨hm,hreal⟩ := energy_add_profile hf hr W hc
  exact order_one_regular_solution hν hT hx hm hreal

/-- The comparison references approximate every energy solution with
the same data. The full unprojected force is allowed. -/
theorem order_one_unique (hν : 0 < ν) (hT : 0 < T) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    {w : ℝ → L2} (hu : Solution ν T x f u) (hw : Solution ν T x f w) :
    EqOn u w (Icc 0 T) := by
  have hx : Velocity x := hu.initial ▸ hu.solenoidal 0 ⟨le_rfl,hT.le⟩
  obtain ⟨_,_,⟨d⟩⟩ := order_one_data hν hT hx hf hr
  intro t ht
  exact tendsto_nhds_unique
    ((EnergyComparison.approximation hν hT (memLp_data hf) hu d.v d.initial d.drives).tendsto_at ht)
    ((EnergyComparison.approximation hν hT (memLp_data hf) hw d.v d.initial d.drives).tendsto_at ht)

/-- Uniqueness, delayed H¹ regularity, and reconstruction of a normalized
pressure for every energy solution. Pressure uniqueness is almost
everywhere in time for each fixed smooth test. -/
theorem order_one_full (hν : 0 < ν) (hT : 0 < T) (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hu : Solution ν T x f u) :
    (∀ w, Solution ν T x f w → EqOn u w (Icc 0 T)) ∧ DelayedBounds.Regular 1 T u ∧
      ∃ p : ℝ → AdjointScalar.scalars →ₗ[ℝ] ℝ, MomentumPressure.FullMomentum ν T u f p ∧
        ∀ p', MomentumPressure.FullMomentum ν T u f p' →
          ∀ q, (fun t => p t q) =ᵐ[volume.restrict (Icc 0 T)] (fun t => p' t q) := by
  have hx : Velocity x := hu.initial ▸ hu.solenoidal 0 ⟨le_rfl,hT.le⟩
  obtain ⟨w,hw,hreg⟩ := order_one_regular_solution hν hT hx hf hr
  obtain ⟨p,hp⟩ := MomentumPressure.reconstruct hu (ForcedMean.integrable_force hf)
  exact ⟨fun _ h => order_one_unique hν hT hf hr hu h,
    EnergyComparison.regular_congr hreg (order_one_unique hν hT hf hr hw hu),
    p,hp,fun _ hp' => hp.unique_test hp' hT.le⟩

end Planar.Periodic
