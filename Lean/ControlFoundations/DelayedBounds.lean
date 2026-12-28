module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedExistence
public import ControlFoundations.ForcedHighBounds
public import ControlFoundations.ForceCauchy
public import ControlFoundations.SpaceTimeInterpolation
public import ControlFoundations.SobolevLimit

/-!
# Positive-time bounds for the approximating physical solutions

One and the same sequence works simultaneously on every subinterval
away from zero. High regularity of the initial trace is never assumed.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DelayedBounds

open Set Filter MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev PhysicalForcedReference EnergyApproximation
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2} {m r : ℕ}

structure Data (m : ℕ) (ν T : ℝ) (x : L2) (f u : ℝ → L2) where
  v : ℕ → Reference (ν / period^2) T
  initial : Tendsto (fun n => velocity (v n) 0) atTop (𝓝 x)
  drives : Tendsto (fun n => ∫ t in Icc 0 T, ‖drive (v n) t - f t‖ ^ 2) atTop (𝓝 0)
  energy : TendstoUniformlyOn (fun n => velocity (v n)) u atTop (Icc 0 T)
  cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
    (∫ t in Icc 0 T, ‖realize (m-1) (field (v n).force t) -
      realize (m-1) (field (v k).force t)‖ ^ 2) < ε
  bound : ∃ B : ℝ, ∀ n, (∫ t in Icc 0 T, ‖realize (m-1) (field (v n).force t)‖ ^ 2) ≤ B

theorem construct (hν : 0 < ν) (hT : 0 < T) (hf : PrescribedForce r T f) (hx : Velocity x) :
    ∃ u, Solution ν T x f u ∧ Nonempty (Data (max 2 r) ν T x f u) := by
  obtain ⟨w,hw,hw'⟩ := initial_sequence hx
  obtain ⟨F,hF,hC,hB⟩ := ForceDensity.cauchy_sequence hf
  obtain ⟨v,hv₀,hvF,u,hu,he,_⟩ := ForcedExistence.of_sequences hν hT
    (memLp_data hf.1) w hw hw' F hF
  refine ⟨u,hu,⟨v,?_,?_,he,?_,?_⟩⟩
  · simpa only [velocity,hv₀] using hw'
  · simpa only [drive,hvF] using hF
  · simpa only [hvF] using hC
  · simpa only [hvF] using hB

namespace Data

variable (d : Data m ν T x f u)
include d

theorem initial_bound : ∃ M : ℝ, ∀ n, ‖realize 0 ((d.v n).state 0)‖ ^ 2 ≤ M := by
  have hc := initial_cauchy (fun n => (d.v n).state 0) d.initial
  obtain ⟨M,hM⟩ := hc.isBounded_range.exists_norm_le
  refine ⟨M^2,fun n => pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  have h := hM _ (mem_range_self n)
  simpa only [PhysicalSobolevLowering.realize_underlying] using
    (show ‖realize 0 ((d.v n).state 0)‖ ≤ M from by
      rw [← RealOrderPhysicalTrajectories.realizeReal_nat, Nat.cast_zero,
        SobolevScale.norm_zero_eq_underlying,RealOrderPhysicalTrajectories.realizeReal_underlying]
      rwa [PhysicalSobolevLowering.realize_underlying] at h)

theorem bounds (hν : 0 < ν) (hm : 1 ≤ m) {a : ℝ} (ha : a ∈ Ioc 0 T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      (∀ t ∈ Icc a T, ‖realize m ((d.v n).state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize (m+1) ((d.v n).state s)‖ ^ 2) ≤ B := by
  obtain ⟨M,hM⟩ := d.initial_bound
  obtain ⟨F,hF⟩ := d.bound
  obtain ⟨B,hB,h⟩ := ForcedHighBounds.delayed_high_bounds m hm
    (div_pos hν (sq_pos_of_pos period_pos)) ha M F
  exact ⟨B,hB,fun n => h (d.v n) (hM n) (hF n)⟩

theorem integrated_cauchy (hν : 0 < ν) (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (hm : 1 ≤ m) {a b : ℝ} (ha : a ∈ Ioc 0 T) (hb : b ≤ T) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
    (∫ t in Icc a b, ‖realize m ((d.v n).state t) - realize m ((d.v k).state t)‖ ^ 2) < ε := by
  obtain ⟨B,hB,h⟩ := d.bounds hν hm ha
  apply SpaceTimeInterpolation.cauchy m ha.1.le hb hB d.v (fun n => (h n).2)
  have hc := ForcedEnergyEstimate.reference_cauchy (div_pos hν (sq_pos_of_pos period_pos))
    (ha.1.trans_le ha.2) d.v (initial_cauchy (fun n => (d.v n).state 0) d.initial)
    (force_cauchy hf (fun n => (d.v n).force) d.drives)
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  exact ⟨N,fun n hn k hk => (hN n hn k hk a ⟨ha.1.le,ha.2⟩).2⟩

theorem higher (hν : 0 < ν) (hm : 1 ≤ m) {a : ℝ} (ha : a ∈ Ioc 0 T) :
    (∀ᵐ t ∂volume.restrict (Icc a T), MemHs (m+1) (u t)) ∧
      IntegrableOn (fun t => hsNorm (m+1) (u t) ^ 2) (Icc a T) := by
  obtain ⟨B,_,h⟩ := d.bounds hν hm ha
  have h' := SobolevLimit.fatou (m+1) ha.1.le (fun n => (d.v n).state)
    (fun n => ((d.v n).state_continuousOn _).mono (Icc_subset_Icc_left ha.1.le))
    d.energy (B := B) (fun n => (h n).2)
  exact ⟨h'.1,h'.2.1⟩

end Data
end ControlFoundations.DelayedBounds
