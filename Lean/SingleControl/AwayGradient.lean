module
public import Boundary.RadialEstimate
public import SingleControl.AwayPotential

/-! # Interior ball estimates up to the wall away from the inlet -/
@[expose] public section
namespace SingleControl.Reversal
open Set Metric LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

variable {Ω Γ A : Set Plane}

private theorem local_dist {x y : Plane} {s : ℝ} (hs : 0 ≤ s)
    (hy : y ∈ closedBall (0:Plane) 1) : dist (x+s • y) x ≤ s := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs]
  rw [mem_closedBall,dist_zero_right] at hy
  exact mul_le_of_le_one_right hs hy

theorem away_gradient (dom : Domain Ω Γ) (hA : A ⊆ frontier Ω) (hne : A.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q B ε : ℝ, 0 ≤ q → q < δ/4 → 0 ≤ B → 0 < ε →
      ∀ u : Plane → ℝ, ContDiff ℝ ∞ u → (∀ x ∈ frontier Ω, u x = 0) →
        (∀ x ∈ Ω, |planarLap u x| ≤ B) →
        (∀ x ∈ Ω, q < infDist x A → |planarLap u x| ≤ ε) →
        ∀ x ∈ Ω, δ ≤ infDist x A → ‖gradient u x‖ ≤ C * (B*q^2+ε) := by
  obtain ⟨P,hP,ha⟩ := away_potential dom hA hne hδ
  obtain ⟨R,hR,hd⟩ := dom.wall_bounds
  obtain ⟨C,hC,hc⟩ := interior_gradient
  refine ⟨2*(C*(3*P)+(1+R)),by positivity,?_⟩
  intro q B ε hq hq' hB hε u hu hw hl ht x hx hx'
  let r := wallDist Ω x / 2
  have hr : 0 < r := half_pos (dom.wall_pos hx)
  have hd' : wallDist Ω x = 2*r := by unfold r; ring
  have hloc {y : Plane} (hy : dist y x ≤ r) :
      y ∈ Ω ∧ r ≤ wallDist Ω y ∧ wallDist Ω y ≤ 3*r := by
    have ha' : wallDist Ω x ≤ wallDist Ω y + dist x y := infDist_le_infDist_add_dist
    have hb' : wallDist Ω y ≤ wallDist Ω x + dist y x := infDist_le_infDist_add_dist
    rw [dist_comm] at ha'
    exact ⟨dom.wall_ball hx (by linarith),by linarith,by linarith⟩
  have hsep {y : Plane} (hy : dist y x ≤ r) : δ/2 ≤ infDist y A := by
    have hn : infDist x A ≤ infDist y A + dist x y := infDist_le_infDist_add_dist
    have ht' : wallDist Ω x ≤ infDist x A := infDist_le_infDist_of_subset hA hne
    rw [dist_comm] at hn
    linarith
  have hnear : ∀ y ∈ closedBall (0:Plane) 1, |u (x+r • y)| ≤ (3*P*(B*q^2+ε))*r := by
    intro y hy
    obtain ⟨hi,_,hdist⟩ := hloc (local_dist hr.le hy)
    apply (ha q B ε hq hq' hB hε u hu hw hl ht _ hi (hsep (local_dist hr.le hy))).trans
    exact (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ P*(B*q^2+ε))).trans_eq (by ring)
  have hsource : ∀ s ∈ Ioo 0 r, ∀ y ∈ closedBall (0:Plane) 1,
      |planarLap u (x+s • y)| ≤ ε := by
    intro s hs y hy
    have hloc' := (local_dist (x := x) hs.1.le hy).trans hs.2.le
    exact ht _ (hloc hloc').1 ((show q < δ/2 by linarith).trans_le (hsep hloc'))
  have hterm : ε*r ≤ (1+R)*(B*q^2+ε) := by
    rw [mul_comm ε]
    exact mul_le_mul (by linarith [hd x hx] : r ≤ 1+R)
      (le_add_of_nonneg_left (by positivity)) hε.le (by positivity)
  apply (hc hu x hr (by positivity) hnear hsource).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end SingleControl.Reversal
