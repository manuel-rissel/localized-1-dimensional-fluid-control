module

public import SingleControl.PulseUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local input for kinetic estimates and compactness
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C : ℝ}

variable {A : Set Plane} {Δ : ℝ}


/-- Conditions on a single mesh. Boundedness of the velocity and of the
packet drift in this definition requires no constant uniform in the mesh.
The sample estimates are on the preceding intervals. -/
structure FixedMesh (dom : Domain (interior A) Γ) (T Δ γ h β C : ℝ) (p : ι → Slot)
    (Z : ℝ → (Scalar (interior A))) (l : VelocityInterpolation (interior A) K)
    (G : Load (interior A) T) (u : V (interior A) T) where
  S : ι → ℝ
  P : ι → ℝ → (Scalar (interior A))
  Y : ℝ → (H (interior A))
  W : (H (interior A))
  old : ι → (Scalar (interior A))
  moved : ι → (Scalar (interior A))
  incoming : ι → (Scalar (interior A))
  nn : 0 ≤ C
  packed : Packed T Δ p
  schedule : History.Started Finset.univ (begins p) (ends p) γ h T
  step : C*h ≤ 1
  radius : ∀ i, (p i).r ≤ C*h
  mass : ∀ i, (p i).bound ≤ C*h
  nonneg : ∀ i, 0 ≤ S i
  sample : ∀ i, h*(1+S i)^2 ≤ β*(h + ∫ r in History.pre (begins p) γ h i, ‖Z r‖^2)
  samples : ∀ i, ∀ᵐ t ∂volume.restrict (Flux.times (p i).stop (p i).r), ‖Z t‖ ≤ S i
  driftBound : ∀ᵐ x ∂volume.restrict (interior A), ‖W x‖ ≤ C
  residual : ∀ i, Flux.Bounds dom (P i) Z Y (p i).r (p i).stop (S i) C
  speed : ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ t ∂volume.restrict (Flux.times (p i).stop (p i).r),
      ∀ᵐ x ∂volume.restrict (interior A), ‖recover dom (P i t) x‖ ≤ L
  displacement : ∀ i, ‖recover dom (moved i-old i)‖ ≤ C*h*S i
  packet : ∀ i, PhysicalBounds dom (p i).r C (incoming i)
  outgoing : ∀ i, Z (ends p i) = moved i + incoming i
  contracted : ∀ i, ‖moved i‖ ≤ S i
  represents : ∀ᵐ t ∂time T, val (interior A) (u t) = recover dom (Z t)
  bounded : ∃ L : ℝ, ∀ᵐ t ∂time T, ‖recover dom (Z t)‖ ≤ L
  equation : ∀ z : X (interior A), CoefficientLaw T
    (fun t => ⟪recover dom (Z t),val (interior A) z⟫_ℝ) (fun t => rhs l 1 u G t z)
    p (fun i => Flux.total dom (p i) (P i) Z Y W) (testGradient z)
    (jumpPair dom old moved incoming (curl (interior A) z))

namespace FixedMesh
variable {dom : Domain (interior A) Γ} {Z : ℝ → (Scalar (interior A))} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {u : V (interior A) T}
  (q : FixedMesh dom T Δ γ h β C p Z l G u)

def slotFlux (i : ι) := Flux.total dom (p i) (q.P i) Z q.Y q.W

def increment (i : ι) := recover dom (q.moved i + q.incoming i) - recover dom (q.old i)

include q

theorem curl_rep : ∀ᵐ t ∂time T, curl (interior A) (u t) = Z t := by
  filter_upwards [q.represents] with t ht
  have hz : u t = reconstruction dom.curl_bijective (Z t) := val_injective dom.isOpen ht
  rw [hz,curl_reconstruction]

theorem measurable : AEStronglyMeasurable Z (time T) :=
  ((curl (interior A)).comp_memLp' (Lp.memLp u)).aestronglyMeasurable.congr q.curl_rep

theorem dual : MemLp (rhs l 1 u G) 2 (time T) := by
  obtain ⟨D,hD⟩ := q.bounded
  apply MemLp.add _ (Lp.memLp G)
  apply velocityRHS_memLp l 1 (Lp.memLp u) MemLp.zero (E := D)
  filter_upwards [q.represents,hD] with t ht hb
  rwa [ht]

theorem square : SquareField p q.slotFlux := by
  intro i
  obtain ⟨L,hL,hl⟩ := q.speed i
  exact (q.residual i).total_square q.nn q.driftBound
    (q.measurable.mono_set (slot_in_time q.packed i)) (q.samples i) (q.nonneg i) hL hl

theorem first (i : ι) : (∫ r in Flux.times (p i).stop (p i).r, ‖q.slotFlux i r‖) ≤
    2*C^2*h*(1+q.S i) := by
  have hc := q.nn
  have hs := q.nonneg i
  have hq := q.schedule.step
  have hv := (q.residual i).total_bound q.nn q.driftBound
    (q.measurable.mono_set (slot_in_time q.packed i)) (q.samples i)
  have hr : √√(p i).r ≤ 1 :=
    (sqrt_le_sqrt (sqrt_le_sqrt ((q.radius i).trans q.step))).trans_eq (by simp)
  have ha := mul_le_mul_of_nonneg_left (q.mass i) (show 0 ≤ C*q.S i by positivity)
  have hb := mul_le_mul_of_nonneg_left (q.radius i) (show 0 ≤ C*(1+q.S i) by positivity)
  have ht := mul_le_of_le_one_right
    (show 0 ≤ C*(1+q.S i)*(p i).r by have := (p i).pos; positivity) hr
  exact hv.2.trans ((add_le_add ha (ht.trans hb)).trans (by
    linarith [mul_nonneg (sq_nonneg C) hq.le]))

end FixedMesh
end SingleControl.Pulse.Cartesian
