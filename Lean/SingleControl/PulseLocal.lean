module

public import SingleControl.PulseSchedule
public import SingleControl.PulseSampled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pre-jump local vorticity and the global sample inequality
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {A Γ : Set Plane} {g C h β S B D : ℝ} {s : Slot}


namespace SlotEnergy

def origin (s : Slot) (g : ℝ) := s.stop-s.r^2-g
def span (s : Slot) (g : ℝ) := g+s.r^2

variable {dom : Domain (interior A) Γ} {z Z P : ℝ → (Scalar (interior A))} {Y : ℝ → (H (interior A))}

/-- The translated pre-jump representative is continuous up to the end.
The global vorticity has the post-jump value there. -/
structure Slice (dom : Domain (interior A) Γ) (s : Slot) (g B : ℝ)
    (Z P : ℝ → (Scalar (interior A))) (Y : ℝ → (H (interior A))) where
  prior : ℝ → (Scalar (interior A))
  U : ℝ → (Scalar (interior A))
  G : ℝ → (H (interior A))
  A₁ : ℝ → (H (interior A))
  F : ℝ → (H (interior A))
  d : ℝ → ℝ
  agrees : ∀ t ∈ Ioo 0 (span s g), prior t = Z (origin s g+t)
  lift : Lifted (span s g) B prior U G A₁ F
    (fun t => inserted dom s.stop s.r P Z Y (origin s g+t)) d

namespace Slice
variable (a : Slice dom s g B Z P Y)

theorem stop_eq : origin s g + span s g = s.stop := by
  unfold origin span
  ring

theorem initial_eq : origin s g + g = s.stop-s.r^2 := by
  unfold origin
  ring

theorem shifted (hg : 0 ≤ g) (f : ℝ → ℝ) :
    (∫ r in Icc 0 (span s g), f (origin s g+r)) =
      ∫ r in Icc (origin s g) s.stop, f r := by
  have h₁ : 0 ≤ span s g := add_nonneg hg (sq_nonneg _)
  have h₂ : origin s g ≤ s.stop := by unfold origin; linarith [sq_nonneg s.r]
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h₁,← intervalIntegral.integral_of_le h₂,
    intervalIntegral.integral_comp_add_left f,add_zero,stop_eq]

include a

theorem preceding (hg : 0 ≤ g) :
    (∫ r in Icc 0 g, ‖a.prior r‖^2) =
    ∫ r in Ioc (origin s g) (s.stop-s.r^2), ‖Z r‖^2 := by
  have he : (∫ r in Icc 0 g, ‖a.prior r‖^2) = ∫ r in Icc 0 g, ‖Z (origin s g+r)‖^2 := by
    apply integral_congr_ae
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact congrArg (fun z => ‖z‖^2) (a.agrees r ⟨hr.1,
      hr.2.trans_le (le_add_of_nonneg_right (sq_nonneg _))⟩)
  have h₂ : origin s g ≤ s.stop-s.r^2 := sub_le_self _ hg
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hg,
    ← intervalIntegral.integral_of_le h₂,intervalIntegral.integral_comp_add_left
      (fun t => ‖Z t‖^2),add_zero,initial_eq]

theorem upper (hg : 0 ≤ g) (ha : Peak a.prior g (span s g) (1+S)) :
    ∀ᵐ t ∂volume.restrict (Flux.times s.stop s.r), ‖Z t‖ ≤ S := by
  rw [Flux.times,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  let r := t-origin s g
  have hr : r ∈ Ioo g (span s g) := by
    unfold r origin span
    constructor <;> linarith [ht.1,ht.2]
  have he := a.agrees r ⟨hg.trans_lt hr.1,hr.2⟩
  rw [show origin s g + r = t by unfold r; ring] at he
  rw [← he]
  exact (ha.upper (Ioo_subset_Icc_self hr)).trans_eq (by ring)

end Slice
end SlotEnergy
end SingleControl.Pulse.Cartesian
