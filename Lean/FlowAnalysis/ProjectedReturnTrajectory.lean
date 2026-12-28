module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LocalizedVisitingCutoff

@[expose] public section

/-!
# The actual smooth planar lift of the localized-source return schedule

The clocked word uses the already constructed complete planar flows. Its
projection is exactly the quotient schedule used for visiting. Both the
spacetime trajectory and its inverse are jointly smooth, and the actual ODE
has a smooth velocity in a fixed finite-dimensional space, supported away
from the temporal endpoints.
-/

noncomputable section

namespace FlowAnalysis.ProjectedReturnTrajectory

open Set Periodization LocalTorusForcing TorusFourier PeriodicForwardFlow PeriodicFlowTorus
open SmoothFlowWords

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}
abbrev Source := LocalizedProjectedSpanning.Source ω
abbrev Word := List (Letter (LocalizedProjectedSpanning.Source ω))

def planarFamily (s : Source (ω := ω)) : ℝ → Plane ≃ₜ Plane :=
  flowHomeomorph (projectedField s)

theorem planarFamily_zero (s : Source (ω := ω)) :
    planarFamily s 0 = Homeomorph.refl Plane := by
  apply Homeomorph.ext
  intro p
  exact flow_zero (projectedField s) p

theorem planarFamily_add (i : Source (ω := ω)) (s t : ℝ) (p : Plane) :
    planarFamily i (s + t) p = planarFamily i s (planarFamily i t p) :=
  flow_add (projectedField i) s t p

theorem scheduled_toTorus (w : Word (ω := ω)) (k t : ℝ) (p : Plane) :
    toTorus (scheduledHomeomorph planarFamily w k t p) =
      scheduledHomeomorph ProjectedFlowAccessibility.family w k t (toTorus p) := by
  induction w generalizing k p with
  | nil => rfl
  | cons a w ih =>
    change toTorus (scheduledHomeomorph planarFamily w (k + 1) t
      (flow (projectedField a.1.1) (letterClock a k t) p)) =
      scheduledHomeomorph ProjectedFlowAccessibility.family w (k + 1) t
        (torusFlow (projectedField a.1.1) (letterClock a k t) (toTorus p))
    rw [ih, torusFlow_toTorus]

theorem scheduled_shift (w : Word (ω := ω)) (k t : ℝ) (p : Plane) (n : Lattice) :
    scheduledHomeomorph planarFamily w k t (p + shift 1 n) =
      scheduledHomeomorph planarFamily w k t p + shift 1 n := by
  induction w generalizing k p with
  | nil => rfl
  | cons a w ih =>
    change scheduledHomeomorph planarFamily w (k + 1) t
        (flow (projectedField a.1.1) (letterClock a k t) (p + shift 1 n)) =
      scheduledHomeomorph planarFamily w (k + 1) t
        (flow (projectedField a.1.1) (letterClock a k t) p) + shift 1 n
    rw [flow_shift, ih]

theorem scheduled_inverse_contDiff (w : Word (ω := ω)) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Plane => (scheduledHomeomorph planarFamily w k q.1).symm q.2) := by
  induction w generalizing k with
  | nil => exact contDiff_snd
  | cons a w ih =>
    exact (PeriodicFlowJoint.flow_contDiff (projectedField a.1.1)).comp
      (((letterClock_contDiff a k).comp contDiff_fst).neg.prodMk (ih (k + 1)))

def trajectoryHomeomorph (w : Word (ω := ω)) (t : ℝ) : Plane ≃ₜ Plane :=
  scheduledHomeomorph planarFamily w 0 (duration w * t)

def trajectory (w : Word (ω := ω)) (t : ℝ) (p : Plane) : Plane :=
  trajectoryHomeomorph w t p

def velocity (w : Word (ω := ω)) (t : ℝ) : Plane → Plane :=
  unitVelocity LocalizedProjectedSpanning.velocity w t

theorem trajectory_toTorus (w : Word (ω := ω)) (t : ℝ) (p : Plane) :
    toTorus (trajectory w t p) =
      unitTrajectory ProjectedFlowAccessibility.family w t (toTorus p) :=
  scheduled_toTorus w 0 (duration w * t) p

theorem trajectory_shift (w : Word (ω := ω)) (t : ℝ) (p : Plane) (n : Lattice) :
    trajectory w t (p + shift 1 n) = trajectory w t p + shift 1 n :=
  scheduled_shift w 0 (duration w * t) p n

theorem trajectory_contDiff (w : Word (ω := ω)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => trajectory w q.1 q.2) :=
  contDiff_unitTrajectory planarFamily
    (fun s => PeriodicFlowJoint.flow_contDiff (projectedField s)) w

theorem trajectory_inverse_contDiff (w : Word (ω := ω)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Plane => (trajectoryHomeomorph w q.1).symm q.2) :=
  (scheduled_inverse_contDiff w 0).comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

theorem trajectory_initial (w : Word (ω := ω)) (p : Plane) : trajectory w 0 p = p :=
  unitTrajectory_initial planarFamily planarFamily_zero w p

theorem trajectory_return_final (words : List (Word (ω := ω))) (p : Plane) :
    trajectory (VisitingLoops.concatenateLoops words) 1 p = p :=
  unitTrajectory_return_final planarFamily planarFamily_zero planarFamily_add words p

theorem trajectory_hasDerivAt (w : Word (ω := ω)) (t : ℝ) (p : Plane) :
    HasDerivAt (fun s => trajectory w s p) (velocity w t (trajectory w t p)) t :=
  unitTrajectory_hasDerivAt planarFamily LocalizedProjectedSpanning.velocity planarFamily_zero
    (fun s t p => flow_hasDerivAt (projectedField s) t p) w t p

theorem velocity_contDiff (w : Word (ω := ω)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => velocity w q.1 q.2) :=
  unitVelocity_contDiff LocalizedProjectedSpanning.velocity
    LocalizedProjectedSpanning.velocity_contDiff w

theorem velocity_tsupport_subset (w : Word (ω := ω)) :
    tsupport (velocity w) ⊆ Ioo (0 : ℝ) 1 :=
  unitVelocity_tsupport_subset LocalizedProjectedSpanning.velocity w

theorem velocity_hasCompactSupport (w : Word (ω := ω)) : HasCompactSupport (velocity w) :=
  unitVelocity_hasCompactSupport LocalizedProjectedSpanning.velocity w

theorem velocity_mem_finite_controlSpace (w : Word (ω := ω)) (t : ℝ) :
    velocity w t ∈ controlSpace LocalizedProjectedSpanning.velocity w :=
  unitVelocity_mem_controlSpace LocalizedProjectedSpanning.velocity w t

theorem velocity_controlSpace_finiteDimensional (w : Word (ω := ω)) :
    FiniteDimensional ℝ (controlSpace LocalizedProjectedSpanning.velocity w) :=
  controlSpace_finiteDimensional LocalizedProjectedSpanning.velocity w

theorem visitingWeight_toTorus (w : Word (ω := ω)) (θ : ℝ → ℝ) (χ : Torus → ℝ) (p : Plane) :
    VisitingWeight.weight (trajectory w) θ (fun x => χ (toTorus x)) p =
      VisitingWeight.weight (unitTrajectory ProjectedFlowAccessibility.family w) θ χ (toTorus p) := by
  unfold VisitingWeight.weight
  apply intervalIntegral.integral_congr
  intro t _
  change θ t * χ (toTorus (trajectory w t p)) =
    θ t * χ (unitTrajectory ProjectedFlowAccessibility.family w t (toTorus p))
  rw [trajectory_toTorus]

/-- Complete smooth returning flow data, with a literal localized smooth
spatial cutoff and a uniform visiting denominator, obtained from the open
control region alone. -/
theorem exists_smooth_planar_return_schedule (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ χ : C(Torus, ℝ), ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => χ (toTorus p)) ∧
      tsupport χ ⊆ ω ∧ (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) ∧
      ∃ words : List (Word (ω := ω)), ∃ δ : ℝ, 0 < δ ∧
        (∀ p, trajectory (VisitingLoops.concatenateLoops words) 0 p = p) ∧
        (∀ p, trajectory (VisitingLoops.concatenateLoops words) 1 p = p) ∧
        ∀ p, δ ≤ VisitingWeight.weight (trajectory (VisitingLoops.concatenateLoops words))
          (visitingWindow (VisitingLoops.concatenateLoops words)) (fun x => χ (toTorus x)) p := by
  obtain ⟨χ, hχs, hχω, hχn, words, δ, hδ, _, _, hweight⟩ :=
    LocalizedVisitingCutoff.exists_localized_return_schedule hω hne
  refine ⟨χ, hχs, hχω, hχn, words, δ, hδ, trajectory_initial _,
    trajectory_return_final words, fun p => ?_⟩
  rw [visitingWeight_toTorus]
  exact hweight (toTorus p)

end FlowAnalysis.ProjectedReturnTrajectory

end
