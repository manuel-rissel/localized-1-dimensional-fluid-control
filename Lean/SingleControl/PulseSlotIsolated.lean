module

public import SingleControl.PulseSlotMotion
import Mathlib.Tactic.Linarith

/-!
# Restriction to an isolated pulse with its preceding gap
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {i : ι}
  {g T Δ t γ h : ℝ} {Q : ι → ℝ → Scalar Ω} {W : ℝ → Scalar Ω}
  {R L : ι → ℝ → H Ω} {a : ℝ → ℝ} {V : H Ω} {z : Scalar Ω}

structure Isolated (p : ι → Slot) (i : ι) (g : ℝ) : Prop where
  gap : 0 ≤ g
  start : 0 ≤ origin (p i) g
  unique : ∀ t ∈ Ioo (origin (p i) g) (p i).stop, ∀ j, t ∈ (p j).window → j = i

namespace Isolated

theorem of_schedule (a : History.Started Finset.univ (begins p) (ends p) γ h T)
    (i : ι) : Isolated p i (γ*h) := by
  have h₀ := (mul_pos a.gap a.step).le
  refine ⟨h₀,a.first i (Finset.mem_univ i),?_⟩
  intro t ht j hj
  by_contra hn
  rcases a.separate j (Finset.mem_univ j) i (Finset.mem_univ i) hn with h'|h'
  · exact (ht.1.trans hj.2).not_ge (le_sub_iff_add_le.mpr h')
  · exact (hj.1.trans ht.2).not_ge ((le_add_of_nonneg_right h₀).trans h')

omit [Fintype ι] in
theorem shifted {f : ℝ → Prop} (a : Isolated p i g)
    (ht : (p i).stop ≤ T) (hf : ∀ᵐ t ∂time T, f t) :
    ∀ᵐ r ∂time (span (p i) g), f (shift (p i) g r) :=
  (shift_measure (p i) g).quasiMeasurePreserving.ae
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc a.start ht) hf)

omit [Fintype ι] in
theorem inside_ae (p : ι → Slot) (i : ι) (g : ℝ) :
    ∀ᵐ r ∂time (span (p i) g),
      shift (p i) g r ∈ Ioo (origin (p i) g) (p i).stop := by
  apply (shift_measure (p i) g).quasiMeasurePreserving.ae
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact ae_restrict_mem measurableSet_Ioo

variable (a' : Isolated p i g)
include a'

omit [Fintype ι] in
theorem outside (ht : t ∈ Ioo (origin (p i) g) (p i).stop) (hn : t ∉ (p i).window) :
    ∀ j, t ∉ (p j).window := by
  intro j hj
  exact hn ((a'.unique _ ht _ hj) ▸ hj)

theorem agrees (hp : Packed T Δ p) (h : PassiveFlux (p i) (Q i) (R i))
    (W : ℝ → Scalar Ω) (ht : t ∈ Ioo (origin (p i) g) (p i).stop) :
    pre (p i) (Q i) W t = remainder p Q W t := by
  rw [pre,Pi.sub_apply,remainder]
  by_cases hi : t ∈ (p i).window
  · have hc : t ∈ Flux.times (p i).stop (p i).r := Ioo_subset_Icc_self hi
    rw [extend,indicator_of_mem hc,active_during hp hi]
  rw [extend_before h (le_of_not_gt (fun hh => hi ⟨hh,ht.2⟩)),active_off (a'.outside ht hi)]

theorem gradient (hp : Packed T Δ p) (L : ι → ℝ → H Ω) (D : ℝ → H Ω)
    (ht : t ∈ Ioo (origin (p i) g) (p i).stop)
    (h : ∀ j, t ∈ Flux.times (p j).stop (p j).r ↔ t ∈ (p j).window) :
    diffusion (p i) (L i) D t = D t - pulseField p L t := by
  rw [diffusion,Pi.sub_apply,extend]
  by_cases hi : t ∈ (p i).window
  · rw [indicator_of_mem ((h i).mpr hi),field_inside hp hi h]
  rw [indicator_of_notMem (mt (h i).mp hi),field_outside (a'.outside ht hi) h]

theorem signal (hp : Packed T Δ p) (ht : t ∈ Ioo (origin (p i) g) (p i).stop) :
    train p t = (p i).signal t := by
  by_cases hi : t ∈ (p i).window
  · exact train_inside hp hi
  rw [train_outside (a'.outside ht hi)]
  exact (Function.notMem_support.mp (fun h => hi ((p i).support (subset_tsupport _ h)))).symm

end Isolated
end SingleControl.Pulse.Cartesian.SlotEnergy
