module

public import SingleControl.PulseLocalEstimate
public import SingleControl.PulseFixedFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordinary trains built from a lifted balance on each slot
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C A₀ D : ℝ}

variable {A : Set Plane} {Δ : ℝ}


open SlotEnergy

/-- A local lifted balance and a global integrated equation for the
velocity after removing each passive packet. The old vorticity at a
jump is the endpoint of the continuous local representative. -/
structure LocalPath (dom : Domain (interior A) Γ) (T γ h A₀ C M : ℝ) (p : ι → Slot)
    (Z : ℝ → (Scalar (interior A))) (l : VelocityInterpolation (interior A) K)
    (G : Load (interior A) T) (u : V (interior A) T) where
  P : ι → ℝ → (Scalar (interior A))
  Y : ℝ → (H (interior A))
  W : (H (interior A))
  flow : ι → Flow
  prior : ι → (Scalar (interior A))
  packet : ∀ i, TimePacket dom (p i).r C (p i).stop (P i) (flow i)
  slice : ∀ i, Slice dom (p i) (γ*h) A₀ Z (P i) Y
  old : ∀ i, prior i = (slice i).prior (span (p i) (γ*h))
  drift : ∀ᵐ x ∂volume.restrict (interior A), ‖W x‖ ≤ M
  velocity : AEStronglyMeasurable Y (time T)
  background : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A), ‖Y t x‖ ≤ M
  outgoing : ∀ i, Z (ends p i) = prior i + P i (ends p i)
  represents : ∀ᵐ t ∂time T, val (interior A) (u t) = recover dom (Z t)
  bounded : ∃ L : ℝ, ∀ᵐ t ∂time T, ‖recover dom (Z t)‖ ≤ L
  equation : ∀ z : X (interior A), CoefficientLaw T
    (fun t => ⟪recover dom (Z t),val (interior A) z⟫_ℝ) (fun t => rhs l 1 u G t z)
    p (fun i => Flux.total dom (p i) (P i) Z Y W) (testGradient z)
    (jumpPair dom prior prior (fun i => P i (ends p i)) (curl (interior A) z))

namespace LocalPath
variable {dom : Domain (interior A) Γ} {Z : ℝ → (Scalar (interior A))} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {u : V (interior A) T} (q : LocalPath dom T γ h A₀ C M p Z l G u)

include q

theorem measurable : AEStronglyMeasurable Z (time T) := by
  refine ((curl (interior A)).comp_memLp' (Lp.memLp u)).aestronglyMeasurable.congr ?_
  filter_upwards [q.represents] with t ht
  have hz : u t = reconstruction dom.curl_bijective (Z t) := val_injective dom.isOpen ht
  change curl (interior A) (u t) = Z t
  rw [hz,curl_reconstruction]

theorem sample (hg : 0 < γ*h) :
    ∃ S : ι → ℝ, ∀ i, 0 ≤ S i ∧ Peak (q.slice i).prior (γ*h) (span (p i) (γ*h)) (1+S i) ∧
    ‖q.prior i‖ ≤ S i ∧ ∀ᵐ t ∂volume.restrict (Flux.times (p i).stop (p i).r), ‖Z t‖ ≤ S i := by
  choose S hs using fun i => (q.slice i).peak hg.le
  exact ⟨S,fun i => q.old i ▸ hs i⟩

end LocalPath
end SingleControl.Pulse.Cartesian
