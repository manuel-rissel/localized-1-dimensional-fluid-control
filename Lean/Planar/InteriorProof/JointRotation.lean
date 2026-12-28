module

public import Planar.InteriorProof.VortexSum

/-! # Simultaneous rotation of the two smaller vortices -/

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

variable {dom : Domain Ω Γ} {a : ℝ} {z : Plane} {w : X Ω}

theorem real_radius (ha : 0 < a) : ‖(a:ℂ)‖ = a := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]

theorem small_wide (ha : 0 < a) (z : Plane) (p : ℂ) :
    Placed z p (a/10) (small a z p) := (small_placed ha z p).mono (by linarith)

theorem pair_disjoint (ha : 0 < a) (z : Plane) {u : ℂ} (hu : ‖u‖ = 1) :
    Disjoint (tsupport (medium a z (u*a))) (tsupport (small a z (u*Centres.p a))) := by
  apply (medium_placed ha z _).disjoint (small_wide ha z _)
  rw [norm_sub_rev,← mul_sub,norm_mul,hu,one_mul,Centres.distance ha]
  linarith

theorem pair_rotates (ha : 0 < a) (z : Plane) :
    Rotating z (fun t => pair a z (phase t)) :=
  (circular_turn_zero (core_circular (by positivity : 0 < a/20) (by linarith : a/20 < a/10))
    z (a:ℂ)).add (circular_turn_zero (seed_circular (a/1000)) z (Centres.p a))
    (fun t => pair_disjoint ha z (phase_norm t))

theorem pair_inside (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω) {u : ℂ} (hu : ‖u‖ = 1) :
    tsupport (pair a z u) ⊆ Ω := by
  apply (tsupport_add _ _).trans
  refine union_subset ((medium_placed ha z _).inside hΩ ha ?_)
    ((small_placed ha z _).inside hΩ ha ?_)
  · rw [norm_mul,hu,real_radius ha]; linarith
  · rw [norm_mul,hu,Centres.radius ha]; linarith

theorem outer_rigid (ha : 0 < a) (z : Plane) {u : ℂ} (hu : ‖u‖ = 1)
    {x : Plane} (hx : x ∈ tsupport (pair a z u)) : RigidAt (outer a z) z x := by
  rcases tsupport_add _ _ hx with hm|hs
  · apply (medium_placed ha z (u*a)).rigid_zero hm (by positivity) (by linarith)
    rw [norm_mul,hu,real_radius ha]; linarith
  · apply (small_placed ha z (u*Centres.p a)).rigid_zero hs (by positivity) (by linarith)
    rw [norm_mul,hu,Centres.radius ha]; linarith

theorem near_pi {p q : ℂ} {r : ℝ} (h : r < ‖p+q‖) :
    ∀ᶠ s : ℝ in 𝓝 π, ∀ t : ℝ, r < ‖phase (t-s)*p - phase t*q‖ := by
  have he : r < ‖Rotations.turn 0 (-1) p - q‖ := by
    simp only [Rotations.turn,sub_zero,neg_one_mul,zero_add,show -p - q = -(p+q) by abel,norm_neg]
    exact h
  simpa only [Rotations.turn,sub_zero,zero_add] using half_separation he

theorem joint_separation (ha : 0 < a) (z : Plane) :
    ∃ δ : ℝ, 0 < δ ∧ δ < π ∧ ∀ s : ℝ, |s-π| < δ →
      ∀ t, Disjoint (tsupport (pair a z (phase (t-s)))) (tsupport (pair a z (phase t))) := by
  have h₁ : a/10 + a/10 < ‖(a:ℂ) + a‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith
  have h₂ : a/10 + a/10 < ‖(a:ℂ) + Centres.p a‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re,Complex.ofReal_re,Centres.p,Profile.p]
    linarith
  have h₃ : a/10 + a/10 < ‖Centres.p a + (a:ℂ)‖ := by rwa [add_comm (Centres.p a)]
  have h₄ : a/10 + a/10 < ‖Centres.p a + Centres.p a‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re,Centres.p,Profile.p]
    linarith
  apply half_interval
  filter_upwards [near_pi h₁,near_pi h₂,near_pi h₃,near_pi h₄] with s hh₁ hh₂ hh₃ hh₄ t
  refine Disjoint.mono (tsupport_add _ _) (tsupport_add _ _) (disjoint_union_left.mpr ?_)
  exact ⟨disjoint_union_right.mpr
    ⟨(medium_placed ha z _).disjoint (medium_placed ha z _) (hh₁ t),
      (medium_placed ha z _).disjoint (small_wide ha z _) (hh₂ t)⟩,
    disjoint_union_right.mpr
    ⟨(small_wide ha z _).disjoint (medium_placed ha z _) (hh₃ t),
      (small_wide ha z _).disjoint (small_wide ha z _) (hh₄ t)⟩⟩

theorem circle_of_orbit {U : ℂ → X Ω} {P : ℝ → Plane → ℝ} (dom : Domain Ω Γ)
    (h : OrbitData Ω P (fun t => U (phase t))) (h₀ : U 1 ∈ Seed.universal w) :
    ∀ u : ℂ, ‖u‖ = 1 → U u ∈ Seed.universal w := by
  intro u hu
  have he := stream_return dom h (fun t => congrArg U (periodic_phase t))
    (by rw [phase_zero]; exact h₀) u.arg
  rwa [phase_arg hu] at he

theorem joint_rotation (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    (h₀ : large dom a z + Shifts.smaller dom a z 1 ∈ Seed.universal w) :
    ∀ u : ℂ, ‖u‖ = 1 → large dom a z + Shifts.smaller dom a z u ∈ Seed.universal w := by
  have h := outer_for dom ha z
  apply circle_of_orbit (U := fun u => large dom a z + Shifts.smaller dom a z u)
    (P := fun t => outer a z + pair a z (phase t)) dom _ h₀
  exact (pair_rotates ha z).orbit h.smooth (outer_steady ha z)
    (fun t _ hx => outer_rigid ha z (phase_norm t) hx)
    ((outer_placed ha z).inside hΩ ha (by rw [norm_zero]; linarith))
    (fun t => pair_inside ha hΩ (phase_norm t))
    (fun t => (h.add (pair_for dom ha z (phase t))).eq) (joint_separation ha z)

end Planar.Interior.Passage
