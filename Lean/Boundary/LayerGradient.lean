module
public import Boundary.RadialEstimate
public import Boundary.LayerPotential

/-!
# Velocity estimate for a smooth source near the wall

Use the ball of radius half the distance to the wall at every point.
On this ball the linear growth of the potential compensates for the
inverse radius in the local estimate. The remaining source term is
small either by the radius itself or by the bound outside the layer.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial Metric
open scoped ContDiff

variable {Ω Γ : Set Plane}

private theorem local_dist {x y : Plane} {s : ℝ} (hs : 0 ≤ s)
    (hy : y ∈ closedBall (0:Plane) 1) : dist (x+s • y) x ≤ s := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs]
  rw [mem_closedBall,dist_zero_right] at hy
  exact mul_le_of_le_one_right hs hy

theorem Domain.layer_gradient (dom : Domain Ω Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q B ε : ℝ, 0 ≤ q → 0 ≤ B → 0 ≤ ε →
      ∀ u : Plane → ℝ, ContDiff ℝ ∞ u → (∀ x ∈ frontier Ω, u x = 0) →
        (∀ x ∈ Ω, |planarLap u x| ≤ B) →
        (∀ x ∈ Ω, q < wallDist Ω x → |planarLap u x| ≤ ε) →
        ∀ x ∈ Ω, ‖gradient u x‖ ≤ C * (B*q+ε) := by
  obtain ⟨A,hA,ha⟩ := dom.layer_potential
  obtain ⟨R,hR,hd⟩ := dom.wall_bounds
  obtain ⟨C,hC,hc⟩ := interior_gradient
  refine ⟨2*(C*(3*A)+(1+R)),by positivity,?_⟩
  intro q B ε hq hB hε u hu hw hl ht x hx
  let r := wallDist Ω x / 2
  have hr : 0 < r := half_pos (dom.wall_pos hx)
  have hd' : wallDist Ω x = 2*r := by unfold r; ring
  have hloc {y : Plane} (hy : dist y x ≤ r) :
      y ∈ Ω ∧ r ≤ wallDist Ω y ∧ wallDist Ω y ≤ 3*r := by
    have ha' : wallDist Ω x ≤ wallDist Ω y + dist x y := infDist_le_infDist_add_dist
    have hb' : wallDist Ω y ≤ wallDist Ω x + dist y x := infDist_le_infDist_add_dist
    rw [dist_comm] at ha'
    exact ⟨dom.wall_ball hx (by linarith),by linarith,by linarith⟩
  have hnear : ∀ y ∈ closedBall (0:Plane) 1, |u (x+r • y)| ≤ (3*A*(B*q+ε))*r := by
    intro y hy
    obtain ⟨hi,_,hdist⟩ := hloc (local_dist hr.le hy)
    apply (ha q B ε hq hB hε u hu hw hl ht _ hi).trans
    exact (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ A*(B*q+ε))).trans_eq (by ring)
  let b := if r ≤ q then B else ε
  have hsource : ∀ s ∈ Ioo 0 r, ∀ y ∈ closedBall (0:Plane) 1,
      |planarLap u (x+s • y)| ≤ b := by
    intro s hs y hy
    obtain ⟨hi,hdist,_⟩ := hloc ((local_dist hs.1.le hy).trans hs.2.le)
    unfold b
    split
    · exact hl _ hi
    · next h => exact ht _ hi ((lt_of_not_ge h).trans_le hdist)
  have hterm : b*r ≤ (1+R)*(B*q+ε) := by
    unfold b
    split
    · next h =>
      exact (mul_le_mul_of_nonneg_left h hB).trans
        ((le_add_of_nonneg_right hε).trans (le_mul_of_one_le_left (by positivity) (by linarith)))
    · rw [mul_comm ε]
      exact mul_le_mul (by linarith [hd x hx] : r ≤ 1+R)
        (le_add_of_nonneg_left (by positivity)) hε (by positivity)
  apply (hc hu x hr (by positivity) hnear hsource).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end LocalizedBoundary
