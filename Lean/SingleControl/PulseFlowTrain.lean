module

public import SingleControl.PulseFlowSplit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactly one signal contributes to the local transport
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

variable {Q : ι → ℝ → Scalar Ω} {L R₀ : ι → ℝ → H Ω}

variable {E : Type} [NormedAddCommGroup E]

theorem open_windows (p : ι → Slot) (T : ℝ) :
    ∀ᵐ t ∂time T, ∀ i, t ∈ Flux.times (p i).stop (p i).r ↔ t ∈ (p i).window := by
  apply ae_all_iff.mpr
  intro i
  exact ae_restrict_of_ae ((show Flux.times (p i).stop (p i).r =ᵐ[volume] (p i).window from
    Ioo_ae_eq_Icc.symm).mono (fun _ h => iff_of_eq h))

theorem field_inside (hp : Packed T Δ p) {i : ι} (ht : t ∈ (p i).window)
    (hs : ∀ j, t ∈ Flux.times (p j).stop (p j).r ↔ t ∈ (p j).window) (F : ι → ℝ → E) :
    pulseField p F t = F i t := by
  rw [pulseField,Finset.sum_eq_single i,indicator_of_mem ((hs i).mpr ht)]
  · exact fun j _ hj => indicator_of_notMem (fun h => Set.disjoint_left.mp
      (hp.separated hj) ((hs j).mp h) ht) _
  · simp

theorem field_outside (ht : ∀ i, t ∉ (p i).window)
    (hs : ∀ j, t ∈ Flux.times (p j).stop (p j).r ↔ t ∈ (p j).window) (F : ι → ℝ → E) :
    pulseField p F t = 0 :=
  Finset.sum_eq_zero (fun j _ => indicator_of_notMem (fun h => ht j ((hs j).mp h)) _)

theorem train_inside (hp : Packed T Δ p) {i : ι} (ht : t ∈ (p i).window) :
    train p t = (p i).signal t := by
  rw [train,Finset.sum_eq_single i]
  · intro j _ hj
    by_contra hn
    exact Set.disjoint_left.mp (hp.separated hj) ((p j).support
      (subset_tsupport _ hn)) ht
  · simp

theorem train_outside (ht : ∀ i, t ∉ (p i).window) : train p t = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra hn
  exact ht i ((p i).support (subset_tsupport _ hn))

namespace Flux
variable {D : Set Plane} {Y F : ℝ → H (interior D)} {V : H (interior D)}
  {d : Domain (interior D) Γ} {w : ℝ → Scalar (interior D)}
  {q : ι → ℝ → Scalar (interior D)}

theorem split_train (hp : Packed T Δ p)
    (hV : ∀ᵐ x ∂volume.restrict (interior D), ‖V x‖ ≤ C) (hc : 0 ≤ C)
    (hf : ∀ᵐ t ∂time T, Advects d (w t) (Y t) V (train p t) (F t))
    (hv : ∀ i, ∀ᵐ t ∂volume.restrict (times (p i).stop (p i).r),
      Valid d (q i t) (remainder p q w t) (Y t)) :
    ∀ᵐ t ∂time T, Advects d (remainder p q w t) (Y t) V 0
      (F t - pulseField p (fun i => passive (p i) (q i) V) t -
        pulseField p (fun i => total d (p i) (q i) (remainder p q w) Y V) t) := by
  have hh : ∀ᵐ t ∂time T, ∀ i, t ∈ times (p i).stop (p i).r →
      Valid d (q i t) (remainder p q w t) (Y t) :=
    ae_all_iff.mpr fun i => ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp (hv i))
  filter_upwards [hf,open_windows p T,hh] with t ha hs h
  by_cases ht : ∃ i, t ∈ (p i).window
  · obtain ⟨i,hi⟩ := ht
    rw [train_inside hp hi] at ha
    rw [field_inside hp hi hs,field_inside hp hi hs]
    have he : w t = remainder p q w t + q i t := by
      rw [remainder,active_during hp hi,sub_add_cancel]
    exact ha.during he hV hc (h i ((hs i).mpr hi))
  · push Not at ht
    rw [train_outside ht] at ha
    rw [field_outside ht hs,field_outside ht hs,sub_zero,sub_zero,
      remainder,active_off ht,sub_zero]
    exact ha

end Flux
end SingleControl.Pulse.Cartesian
