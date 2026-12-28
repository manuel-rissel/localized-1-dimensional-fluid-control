module

public import Planar.InteriorProof.JointRotation

/-! # The steady base in the second rotation -/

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

variable {dom : Domain Ω Γ} {a : ℝ} {z : Plane} {d p : ℂ}

def innerBase (a : ℝ) (z : Plane) (d : ℂ) :=
  pair a z (d/a) - medium a z a

theorem permitted_scale (ha : 0 < a) (hd : d ∈ Centres.permitted a) :
    ‖d/a‖ = 1 := by rw [norm_div,hd.1,real_radius ha,div_self ha.ne']

theorem pair_scale (ha : 0 < a) (z : Plane) (d : ℂ) :
    pair a z (d/a) = medium a z d + small a z (Centres.moved a d) := by
  unfold pair
  rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne'),
    show d/a * Centres.p a = Centres.moved a d by unfold Centres.moved; ring]

theorem inner_for (dom : Domain Ω Γ) (ha : 0 < a) (z : Plane) (d : ℂ) :
    StreamFor (innerBase a z d)
      (Shifts.smaller dom a z (d/a) - middle dom a (z+Profile.c a)) :=
  (pair_for dom ha z _).sub (medium_for dom ha z (a:ℂ))

theorem inner_steady (dom : Domain Ω Γ) (ha : 0 < a)
    (hd : d ∈ Centres.permitted a) (z : Plane) :
    Moments.selfCurl (innerBase a z d) = 0 := by
  have hu := permitted_scale ha hd
  have hp : Moments.selfCurl (pair a z (d/a)) = 0 := by
    simpa only [phase_arg hu] using (pair_rotates ha z).steady (d/a).arg
  have he : Disjoint (tsupport (pair a z (d/a))) (tsupport (medium a z a)) := by
    rw [pair_scale ha]
    refine Disjoint.mono_left (tsupport_add _ _) (disjoint_union_left.mpr ?_)
    exact ⟨(medium_placed ha z _).separate (medium_placed ha z _) hd.2.1,
      (small_wide ha z _).separate (medium_placed ha z _) hd.2.2.1⟩
  exact steady_diff (pair_for dom ha z _).smooth (medium_for dom ha z _).smooth
    hp (medium_steady ha _ _) he

theorem inner_inside (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    (hd : d ∈ Centres.permitted a) : tsupport (innerBase a z d) ⊆ Ω :=
  (tsupport_sub _ _).trans (union_subset (pair_inside ha hΩ (permitted_scale ha hd))
    ((medium_placed ha z (a:ℂ)).inside hΩ ha (by rw [real_radius ha]; linarith)))

/-- The other two stationary streams vanish near the entire moving disk. -/
theorem inner_rigid (ha : 0 < a) (hd : d ∈ Centres.permitted a) (z : Plane)
    (hp : ‖p-d‖ < 7*(a/160)) {x : Plane} (hx : x ∈ tsupport (small a z p)) :
    RigidAt (innerBase a z d) (center z d) x := by
  have hq := (small_placed ha z p).distance hx
  have hl : a/1000 + ‖p-d‖ < a/20 := by linarith
  have h₁ : Complex.equivRealProdCLM.symm (x-z) ∈ Metric.closedBall d (a/10) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ p d).trans
      ((add_le_add hq le_rfl).trans (by linarith))
  have h₂ : x ∉ tsupport (medium a z a) := fun h =>
    disjoint_left.mp hd.2.1 h₁ (medium_placed ha z _ x h)
  have h₃ : x ∉ tsupport (small a z (Centres.moved a d)) := fun h =>
    disjoint_left.mp hd.2.2.2 (small_wide ha z _ x h) h₁
  apply ((small_placed ha z p).rigid hx (by positivity) (by linarith : a/20 < a/10) hl).congr
  unfold innerBase
  rw [pair_scale ha]
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h₂,
    notMem_tsupport_iff_eventuallyEq.mp h₃] with y hy hz
  simp only [Pi.sub_apply,Pi.add_apply,hy,hz,Pi.zero_apply,add_zero,sub_zero]
  rfl

theorem inner_small_inside (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    (hd : d ∈ Centres.permitted a) (hp : ‖p-d‖ < 7*(a/160)) : tsupport (small a z p) ⊆ Ω := by
  apply (small_placed ha z p).inside hΩ ha
  have he := norm_le_norm_sub_add p d
  rw [hd.1] at he
  linarith

end Planar.Interior.Passage
