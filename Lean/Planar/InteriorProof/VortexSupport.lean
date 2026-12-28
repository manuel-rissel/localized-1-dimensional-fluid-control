module

public import Planar.InteriorProof.RotatingCentres

/-! # Stream supports in the complex coordinate chart -/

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

variable {z x : Plane} {u v : ℂ} {r s a b B : ℝ} {f g : Plane → ℝ}

/-- Placement of a stream in the flat chart. -/
def Placed (z : Plane) (u : ℂ) (r : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ x ∈ tsupport f, Complex.equivRealProdCLM.symm (x-z) ∈ Metric.closedBall u r

theorem move_placed (z : Plane) (u : ℂ) (hr : 0 < r)
    (hf : ∀ x ∈ tsupport f, Profile.sq x ≤ r^2) :
    Placed z u r (move f (center z u)) := by
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm,← dist_center]
  exact move_radius hr hf hx

theorem core_placed (z : Plane) (u : ℂ) (b : ℝ) (hB : 0 < B) :
    Placed z u B (move (coreStream b B) (center z u)) :=
  move_placed z u hB (core_radius b hB)

theorem seed_placed (z : Plane) (u : ℂ) (hr : 0 < r) :
    Placed z u r (move (Seed.stream r) (center z u)) :=
  move_placed z u hr (fun _ => Seed.stream_support)

theorem Placed.disjoint (hf : Placed z u r f) (hg : Placed z v s g)
    (hd : r+s < ‖u-v‖) : Disjoint (tsupport f) (tsupport g) := by
  have he : Disjoint (Metric.closedBall u r) (Metric.closedBall v s) :=
    Metric.closedBall_disjoint_closedBall (by rwa [dist_eq_norm])
  exact disjoint_left.mpr fun y hy hy' => disjoint_left.mp he (hf y hy) (hg y hy')

theorem Placed.mono (hf : Placed z u r f) (hr : r ≤ s) : Placed z u s f :=
  fun _ hx => Metric.closedBall_subset_closedBall hr (hf _ hx)

theorem Placed.separate (hf : Placed z u r f) (hg : Placed z v s g)
    (hd : Disjoint (Metric.closedBall u r) (Metric.closedBall v s)) :
    Disjoint (tsupport f) (tsupport g) :=
  disjoint_left.mpr fun y hy hy' => disjoint_left.mp hd (hf y hy) (hg y hy')

theorem Placed.distance (hf : Placed z u r f) (hx : x ∈ tsupport f) :
    ‖Complex.equivRealProdCLM.symm (x-z) - u‖ ≤ r := by
  rw [← dist_eq_norm]
  exact hf _ hx

theorem Placed.inside (hf : Placed z u r f) (hΩ : disk z (3*a) ⊆ Ω)
    (ha : 0 < a) (h : r + ‖u‖ < 3*a) : tsupport f ⊆ Ω := by
  intro x hx
  apply hΩ
  rw [mem_disk (by positivity),dist_eq_norm,← map_sub]
  exact (norm_le_norm_sub_add _ u).trans_lt ((add_le_add (hf.distance hx) le_rfl).trans_lt h)

theorem Placed.rigid (hf : Placed z u r f) (hx : x ∈ tsupport f) (hb : 0 < b) (hB : b < B)
    (h : r + ‖u-v‖ < b) :
    RigidAt (move (coreStream b B) (center z v)) (center z v) x := by
  apply core_rigid hb hB
  rw [sq_dist,dist_center]
  apply (sq_lt_sq₀ (norm_nonneg _) hb.le).mpr
  exact (norm_sub_le_norm_sub_add_norm_sub _ u v).trans_lt
    ((add_le_add (hf.distance hx) le_rfl).trans_lt h)

theorem Placed.rigid_zero (hf : Placed z u r f) (hx : x ∈ tsupport f)
    (hb : 0 < b) (hB : b < B) (h : r + ‖u‖ < b) :
    RigidAt (move (coreStream b B) z) z x := by
  simpa only [show center z 0 = z by simp [center]] using
    hf.rigid (v := 0) hx hb hB (by rwa [sub_zero])

theorem core_compact (b : ℝ) (hB : 0 < B) : HasCompactSupport (coreStream b B) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) B)
  intro x hx
  have h := core_radius b hB x (subset_tsupport _ hx)
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold Profile.sq at h
  rw [max_le_iff]
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) hB.le).mp <;>
    rw [sq_abs] <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2]

end Planar.Interior.Passage
