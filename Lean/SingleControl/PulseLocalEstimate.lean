module

public import SingleControl.PulseLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local lifted balance yields the global sample bound
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {A Γ : Set Plane} {g C h β S B D : ℝ} {s : Slot}


namespace SlotEnergy

variable {dom : Domain (interior A) Γ} {z Z P : ℝ → (Scalar (interior A))} {Y : ℝ → (H (interior A))}

namespace Slice
variable (a : Slice dom s g B Z P Y)

theorem small (hg : 0 ≤ g) (hv : Flux.Bounds dom P Z Y s.r s.stop S D)
    (hd : D^2 * √s.r ≤ 1/32) :
    (∫ r in Icc 0 (span s g), ‖inserted dom s.stop s.r P Z Y (origin s g+r)‖^2) ≤
      (1+S)^2/32 := by
  rw [shifted (s := s) hg (fun t => ‖inserted dom s.stop s.r P Z Y t‖^2)]
  have he : (fun t => ‖inserted dom s.stop s.r P Z Y t‖^2) =
      (Flux.times s.stop s.r).indicator (fun t => ‖Flux.extra dom (P t) (Z t) (Y t)‖^2) := by
    ext t
    by_cases ht : t ∈ Flux.times s.stop s.r <;> simp [inserted,ht]
  have hs : Flux.times s.stop s.r ⊆ Icc (origin s g) s.stop :=
    Icc_subset_Icc_left (sub_le_self _ hg)
  rw [he,setIntegral_indicator (t := Flux.times s.stop s.r) measurableSet_Icc,
    inter_eq_self_of_subset_right hs]
  have hh := (sqrt_le_iff.mp hv.squareBound).2
  refine hh.trans ?_
  rw [mul_pow,mul_pow,sq_sqrt (sqrt_nonneg _)]
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (1+S))]

include a

theorem sampled (hg : 0 < g) (hbg : B*span s g ≤ 1/16)
    (hp : Peak a.prior g (span s g) (1+S))
    (hv : Flux.Bounds dom P Z Y s.r s.stop S D)
    (hd : D^2 * √s.r ≤ 1/32) {c : ℝ} (hc : 0 ≤ c)
    (hh : h ≤ c*g) (hh' : g ≤ h) :
    h*(1+S)^2 ≤ c*(36*(1+B)^2+8)*
      (h + ∫ r in Ioc (origin s g) (s.stop-s.r^2), ‖Z r‖^2) := by
  rw [← a.preceding hg.le]
  exact a.lift.sample ⟨hg.le,le_add_of_nonneg_right (sq_nonneg _)⟩ hp hbg
    (small hg.le hv hd) hc hh hh'

theorem peak (hg : 0 ≤ g) :
    ∃ S : ℝ, 0 ≤ S ∧ Peak a.prior g (span s g) (1+S) ∧ ‖a.prior (span s g)‖ ≤ S ∧
    ∀ᵐ t ∂volume.restrict (Flux.times s.stop s.r), ‖Z t‖ ≤ S := by
  have hgg : g ≤ span s g := le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨b,hb⟩ := a.lift.peak ⟨hg,hgg⟩
  have he : Peak a.prior g (span s g) (1+(b-1)) := by rwa [add_sub_cancel]
  exact ⟨b-1,sub_nonneg.mpr hb.one_le,he,hb.upper (right_mem_Icc.mpr hgg),a.upper hg he⟩

end Slice
end SlotEnergy
end SingleControl.Pulse.Cartesian
