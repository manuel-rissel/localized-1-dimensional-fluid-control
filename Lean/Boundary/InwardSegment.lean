module
public import Boundary.Statement
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A common inward translation near a boundary point

A direction in which the defining function decreases at the boundary point
works on a whole ball. Take a short step in this direction. The end of the
step is interior even for nearby starting points outside the domain.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Spatial Filter Metric
open scoped Topology ContDiff

private theorem negative_direction {ρ : Plane → ℝ} {x : Plane} (hn : gradient ρ x ≠ 0) :
    ∃ w : Plane, fderiv ℝ ρ x w < 0 := by
  by_contra! h
  have hz (w : Plane) : fderiv ℝ ρ x w = 0 :=
    le_antisymm (neg_nonneg.mp (by rw [← map_neg]; exact h (-w))) (h w)
  exact hn (by simp [gradient, hz])

/-- A fixed translation carries a neighbourhood into the domain. Segments
starting inside the domain stay inside throughout the translation. -/
theorem Domain.inward_segment {Ω Γ : Set Plane} (dom : Domain Ω Γ) {x : Plane}
    (hx : x ∈ frontier Ω) :
    ∃ v : Plane, ∀ᶠ y in 𝓝 x, y + v ∈ Ω ∧
      (y ∈ Ω → ∀ t ∈ Icc (0:ℝ) 1, y + t • v ∈ Ω) := by
  obtain ⟨ρ, hρ, hx₀, hn, hΩ⟩ := dom.smooth x hx
  obtain ⟨w, hw⟩ := negative_direction hn
  have hd : Continuous (fun y ↦ fderiv ℝ ρ y w) :=
    (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (hΩ.and (hd.continuousAt.eventually (eventually_lt_nhds hw)))
  have h₀ : x ∈ ball x r := mem_ball_self hr
  have hc : Continuous (fun ε : ℝ ↦ x + ε • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), x + ε • w ∈ ball x r :=
    hc.continuousWithinAt.eventually (isOpen_ball.eventually_mem (by simpa using h₀))
  obtain ⟨ε, hv, hε⟩ := (he.and self_mem_nhdsWithin).exists
  let v := ε • w
  have hseg {y : Plane} (hy : y ∈ ball x r) (hyv : y + v ∈ ball x r)
      {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : y + t • v ∈ ball x r :=
    (convex_ball x r).add_smul_mem hy hyv ht
  have hdec {y : Plane} (hy : y ∈ ball x r) (hyv : y + v ∈ ball x r) :
      StrictAntiOn (fun t : ℝ ↦ ρ (y + t • v)) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hρ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    intro t ht
    have hp : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add y
    have hq := (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp
    change deriv (ρ ∘ fun s : ℝ ↦ y + s • v) t < 0
    rw [hq.deriv, show v = ε • w from rfl, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hε (hb (hseg hy hyv (interior_subset ht))).2
  have hxv : x + v ∈ Ω := by
    apply (hb hv).1.mpr
    simpa [hx₀, v] using hdec h₀ hv (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have ha : Continuous (fun y : Plane ↦ y + v) := continuous_id.add continuous_const
  refine ⟨v, ?_⟩
  filter_upwards [ball_mem_nhds x hr,
    ha.continuousAt.eventually (isOpen_ball.eventually_mem hv),
    ha.continuousAt.eventually (dom.isOpen.eventually_mem hxv)] with y hy hyv hyΩ
  refine ⟨hyΩ, fun h t ht ↦ (hb (hseg hy hyv ht)).1.mpr ?_⟩
  have hle := (hdec hy hyv).antitoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1
  exact lt_of_le_of_lt hle (by simpa using (hb hy).1.mp h)

end LocalizedBoundary
