module

public import Planar.InteriorProof.InnerCore

/-! # The second rotation and the physical seed differences -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set hiding center
open Filter MeasureTheory LocalizedBoundary
open LocalizedBoundary.Spatial hiding turn
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
open scoped Real

variable {dom : Domain Ω Γ} {a : ℝ} {z : Plane} {w : X Ω} {d p : ℂ}

theorem single_separation (ha : 0 < a) (z : Plane) (hl : a/160 ≤ ‖p-d‖) :
    ∃ δ : ℝ, 0 < δ ∧ δ < π ∧ ∀ s : ℝ, |s-π| < δ →
      ∀ t, Disjoint (tsupport (-small a z (Rotations.turn d (phase (t-s)) p)))
        (tsupport (-small a z (Rotations.turn d (phase t) p))) := by
  have h : a/1000 + a/1000 < ‖Rotations.turn d (-1) p - p‖ := by
    have he : Rotations.turn d (-1) p - p = (-2:ℂ) * (p-d) := by
      unfold Rotations.turn
      ring
    rw [he,norm_mul,norm_neg]
    norm_num
    linarith
  apply half_interval
  filter_upwards [half_separation h] with s hs t
  rw [tsupport_neg,tsupport_neg]
  exact (small_placed ha z _).disjoint (small_placed ha z _) (hs t)

theorem single_rotation (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    (hd : d ∈ Centres.permitted a) (hl : a/160 ≤ ‖p-d‖) (hu : ‖p-d‖ < 7*(a/160))
    (h₀ : secondOrbit dom a z d p 1 ∈ Seed.universal w) :
    ∀ u : ℂ, ‖u‖ = 1 → secondOrbit dom a z d p u ∈ Seed.universal w := by
  let W (t : ℝ) := small a z (Rotations.turn d (phase t) p)
  have hr : Rotating (center z d) W :=
    circular_turn (seed_circular (a/1000)) z d p
  have ht (t : ℝ) : ‖Rotations.turn d (phase t) p - d‖ < 7*(a/160) :=
    (Rotations.turn_radius (phase_norm t) d p).trans_lt hu
  have he (t) : ⇑(curl Ω (secondOrbit dom a z d p (phase t))) =ᵐ[volume.restrict Ω]
      planarLap (innerBase a z d + -W t) := by
    rw [secondOrbit,sub_eq_add_neg]
    exact ((inner_for dom ha z d).add (small_for dom ha z _).neg).eq
  apply circle_of_orbit (P := fun t => innerBase a z d + -W t) dom _ h₀
  apply hr.neg.orbit (inner_for dom ha z d).smooth (inner_steady dom ha hd z) _
    (inner_inside ha hΩ hd) _ he (single_separation ha z hl)
  · intro t x hx
    rw [tsupport_neg] at hx
    exact inner_rigid ha hd z (ht t) hx
  · intro t
    rw [tsupport_neg]
    exact inner_small_inside ha hΩ hd (ht t)

/-- Both uses of the rotation rule take place in the same closed
subspace. No individual summand is taken to be an available direction. -/
theorem translated_seed (dom : Domain Ω Γ) (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) (hm : w ∈ Seed.universal w) :
    ∃ y : Plane, disk y (4*(a/160)) ⊆ Ω ∧
      (∀ x ∈ disk y (4*(a/160)), (a/160)^2 < Profile.sq (x-(z+Profile.p a))) ∧
      ∀ x ∈ disk y (3*(a/160)), vortex dom (Seed.stream (a/1000)) x -
        vortex dom (Seed.stream (a/1000)) (z+Profile.p a) ∈ Seed.universal w := by
  have h₀ : large dom a z + Shifts.smaller dom a z 1 ∈ Seed.universal w := by
    simp only [Shifts.smaller,one_mul,center_c,center_p,← add_assoc]
    rwa [decomposition dom ha hΩ hw]
  refine centers (A := large dom a z) (M := middle dom a (z + Profile.c a))
    (U := Shifts.smaller dom a z) ha hΩ ?_ (joint_rotation ha hΩ h₀) ?_
  · rwa [decomposition dom ha hΩ hw]
  intro d hd F _ b hb hl hu hstart
  have h₁ : secondOrbit dom a z d (F (Centres.p a)) 1 ∈ Seed.universal w := by
    simp only [secondOrbit,Rotations.turn,one_mul,add_sub_cancel]
    exact hstart
  exact single_rotation ha hΩ hd hl hu h₁ b hb

end Planar.Interior.Passage
