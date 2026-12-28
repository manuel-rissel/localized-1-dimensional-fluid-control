module

public import SingleControl.PulseSubtract
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vorticity increments after removing all open slots
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T Δ K C t : ℝ} {s : Slot} {dom : Domain Ω Γ}
  {W P : ℝ → Scalar Ω} {R A : ℝ → H Ω}

theorem PassiveFlux.weak (a : PassiveFlux s P A) (h₀ : 0 ≤ s.stop-s.r^2)
    {z : Scalar Ω} {g : H Ω} (hz : DirichletGraph z g) (ht : 0 ≤ t) :
    (∫ r in Ioc 0 t ∩ Flux.times s.stop s.r, ⟪A r,g⟫_ℝ) =
      ⟪z,s.window.indicator P t⟫_ℝ +
      (if s.stop ≤ t then ⟪z,P s.stop⟫_ℝ else 0) := by
  have := Flux.finite_duration s.stop s.r
  have hi : IntegrableOn A (Ioc 0 t ∩ Flux.times s.stop s.r) :=
    IntegrableOn.mono_set (a.square.integrable (by norm_num)) inter_subset_right
  simp_rw [real_inner_comm g _]
  rw [show (∫ r in Ioc 0 t ∩ Flux.times s.stop s.r, ⟪g,A r⟫_ℝ) =
    ⟪g,∫ r in Ioc 0 t ∩ Flux.times s.stop s.r, A r⟫_ℝ from
    (innerSL ℝ g).integral_comp_comm hi]
  obtain ⟨q,hq,hg⟩ := hz
  have hl := hg.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := ∫ r in Ioc 0 t ∩ Flux.times s.stop s.r, A r))
  have hh := hq.inner (𝕜 := ℝ) (tendsto_const_nhds (x := s.window.indicator P t))
  have he (n : ℕ) := a.increment h₀ (q n) ht
  split
  · rename_i he'
    simp only [ite_eq_left he'] at he
    exact tendsto_nhds_unique hl ((hh.add (hq.inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := P s.stop)))).congr fun n => (he n).symm)
  · rename_i he'
    simp only [ite_eq_right he',add_zero] at he
    rw [add_zero]
    exact tendsto_nhds_unique hl (hh.congr fun n => (he n).symm)

variable {Q : ι → ℝ → Scalar Ω} {L : ι → ℝ → H Ω}

theorem subtraction (hp : Packed T Δ p) (hs : ∀ i, PassiveFlux (p i) (Q i) (L i))
    (hw : WeakFlux T W A) (ha : MemLp A 2 (time T))
    {z : Scalar Ω} {g : H Ω} (hz : DirichletGraph z g) (ht : t ∈ Icc 0 T) :
    ⟪z,remainder p Q W t⟫_ℝ =
      ⟪z,remainder p Q W 0⟫_ℝ + (∫ r in Ioc 0 t, ⟪A r - pulseField p L r,g⟫_ℝ) +
      ∑ i, if (p i).stop ≤ t then ⟪z,Q i (p i).stop⟫_ℝ else 0 := by
  have hμ : volume.restrict (Ioc (0:ℝ) t) ≤ time T :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hi := (ha.mono_measure hμ).integrable (by norm_num)
  have hl : SquareField p L := fun i => (hs i).square
  have hj := ((hl.mem T).mono_measure hμ).integrable (by norm_num)
  have hg : (∫ r in Ioc 0 t, ⟪A r,g⟫_ℝ) = ⟪z,W t⟫_ℝ - ⟪z,W 0⟫_ℝ := by
    rw [← inner_sub_right,hw.graph hz ht,intervalIntegral.integral_of_le ht.1]
    simp_rw [real_inner_comm g _]
    exact (innerSL ℝ g).integral_comp_comm hi
  have hr (i : ι) := (hs i).weak (hp.afterZero i) hz ht.1
  simp_rw [inner_sub_left]
  rw [integral_sub (Integrable.inner_const hi _) (Integrable.inner_const hj _),
    hg,hl.integral,remainder_zero hp,remainder,inner_sub_right,active,inner_sum]
  simp_rw [hr,Finset.sum_add_distrib]
  abel

end SingleControl.Pulse.Cartesian
