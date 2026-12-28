module
public import Boundary.LayerDefs
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Interior balls and distance to the wall

On the closure, the sum of the squared gradient of a defining
function and the distance to the wall has a positive minimum.
This permits a single comparison constant for every layer width.
-/
@[expose] public section
namespace LocalizedBoundary
open Set Spatial Metric
open scoped ContDiff

variable {Ω Γ : Set Plane}

theorem Domain.wall_ne (dom : Domain Ω Γ) : (frontier Ω).Nonempty := by
  obtain ⟨x,hx⟩ := dom.accessible
  obtain ⟨U,_,he⟩ := dom.arc
  rw [he] at hx
  exact ⟨x,hx.2⟩

theorem Domain.wall_pos (dom : Domain Ω Γ) {x : Plane} (hx : x ∈ Ω) :
    0 < wallDist Ω x := by
  apply (isClosed_frontier.notMem_iff_infDist_pos dom.wall_ne).mp
  exact fun hw => hw.2 (dom.isOpen.interior_eq.symm ▸ hx)

theorem Domain.wall_bounds (dom : Domain Ω Γ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ Ω, wallDist Ω x ≤ R := by
  obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (continuous_infDist_pt (s := frontier Ω)).continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun x hx => le_max_of_le_right ?_⟩
  have h := hC x (subset_closure hx)
  rw [Real.norm_of_nonneg infDist_nonneg] at h
  exact h

theorem Domain.wall_ball (dom : Domain Ω Γ) {x : Plane} (hx : x ∈ Ω) {z : Plane}
    (hz : dist z x < wallDist Ω x) : z ∈ Ω := by
  have hp := dom.wall_pos hx
  refine (convex_ball x (wallDist Ω x)).isPreconnected.subset_of_closure_inter_subset
    dom.isOpen ⟨x,mem_ball_self hp,hx⟩ ?_ hz
  rintro y ⟨hy,hd⟩
  by_contra h
  have hw : y ∈ frontier Ω := ⟨hy,by rwa [dom.isOpen.interior_eq]⟩
  exact (not_lt.mpr (infDist_le_dist_of_mem (x := x) hw)) ((dist_comm x y).trans_lt hd)

theorem Domain.wall_coercive (dom : Domain Ω Γ) {u : Plane → ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ∀ x ∈ frontier Ω, u x = 0)
    (hp : ∀ x ∈ Ω, 0 < u x) (hn : ∀ x ∈ frontier Ω, gradient u x ≠ 0) :
    ∃ L c : ℝ, 0 ≤ L ∧ 0 < c ∧ ∀ x ∈ Ω, 0 ≤ u x ∧
      u x ≤ L * wallDist Ω x ∧ c ≤ ‖gradient u x‖^2 + wallDist Ω x := by
  obtain ⟨R,hR⟩ := dom.bounded.isCompact_closure.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨L,hL⟩ := hu.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Plane) R) (isCompact_closedBall _ _)
  have hc : Continuous (fun x => ‖gradient u x‖^2 + wallDist Ω x) :=
    ((continuous_gradient hu).norm.pow 2).add (continuous_infDist_pt _)
  obtain ⟨y,hy,hmin⟩ := dom.bounded.isCompact_closure.exists_isMinOn
    (dom.nonempty.mono subset_closure) hc.continuousOn
  refine ⟨L,_,L.coe_nonneg,?_,fun x hx => ⟨(hp x hx).le,?_,hmin (subset_closure hx)⟩⟩
  · by_cases h : y ∈ Ω
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (dom.wall_pos h)
    have hw' : y ∈ frontier Ω := ⟨hy,by rwa [dom.isOpen.interior_eq]⟩
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr (hn _ hw'))) infDist_nonneg
  obtain ⟨z,hz,he⟩ := isClosed_frontier.exists_infDist_eq_dist dom.wall_ne x
  have h := hL.dist_le_mul (x := x) (hR (subset_closure hx)) (y := z) (hR (frontier_subset_closure hz))
  rwa [hw _ hz,dist_zero_right,Real.norm_of_nonneg (hp x hx).le,← he] at h

end LocalizedBoundary
