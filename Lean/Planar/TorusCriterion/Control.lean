module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Last

/-! # Control by any locally saturating family on the torus -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open ControlFoundations.Registry
open PhysicalObservations (representativeField)
open FiniteControls

variable {ι : Type} [Fintype ι]

/-- Theorem 4.2 for arbitrary finite profile families on the torus.
Spatial and velocity coordinates are pulled back to the unit cell.
The conclusion uses physical velocities, force and observations. -/
theorem periodic_control_of_saturation (g : ι → SmoothField) (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hs : LocallySaturating (spanFamily g)) :
    Controls (fun i => representativeField (g i)) := by
  intro ν T ε hν hT hε r k _ f hf hr x hx v hv L
  have hG := fun i => mean_representative (hz i)
  have ht : T / 2 ∈ Ioc (0:ℝ) T := ⟨half_pos hT, (half_lt_self hT).le⟩
  have hf₀ := energy_data hf
  have hj := jumps hg hz hs hν hT (Periodic.order_one_approx hf₀ hr)
    (Periodic.OrderOne.free_endpoint hν hf₀ hr)
  by_cases h : 2 ≤ r
  · have h1 : 1 ≤ r := by omega
    have hd : PrescribedForce r T f :=
      ⟨by simpa only [max_eq_right h, max_eq_right h1] using hf,hr⟩
    obtain ⟨u,hu,⟨d⟩⟩ := DelayedBounds.construct hν hT hd hx
    obtain ⟨w,hw,hwe⟩ :=
      d.continuous_phase hν (EnergyApproximation.memLp_data hf) (le_max_left _ _) ht
    obtain ⟨u₁,hu₁,⟨d₁⟩⟩ := Periodic.order_one_data hν hT hx hf₀ hr
    obtain ⟨w₁,hw₁,hwe₁⟩ := Periodic.order_one_continuous_phase d₁ hν hf₀ ht
    have he₁ := Periodic.order_one_unique hν hT hf₀ hr hu₁ hu
    exact hits_of_last_approx (le_max_right 2 r) hT hε hf₀ hr hG hx hu w hwe
      (last_approx hν hT hd hu w hw hwe w₁ hw₁
        (fun t ht' => (hwe₁ t ht').trans (he₁ (Icc_subset_Icc_left ht.1.le ht'))) hj) v hv L
  · have h1 : r ≤ 1 := by omega
    obtain ⟨u,hu,⟨d⟩⟩ := Periodic.order_one_data hν hT hx hf₀ hr
    obtain ⟨w,hw,hwe⟩ := Periodic.order_one_continuous_phase d hν hf₀ ht
    exact hits_of_last_jump h1 hT hε hf₀ hr hG hj hx hu w hw hwe v hv L

end Planar.TorusCriterion
