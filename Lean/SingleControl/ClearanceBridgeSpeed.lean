module
public import SingleControl.ClearanceBridgeDepth

/-! # A trajectory cannot hit the wall from inside away from the inlet -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

open Metric SingleControl.Reversal

variable {ρ : Plane → ℝ} {x : Plane}

/-- The outward derivative can grow at most linearly in the depth on
the interior side of a wall neighborhood disjoint from the inlet. -/
theorem speed (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hρ : ContDiff ℝ ∞ ρ) (hi : ∀ z, z ∈ Ω ↔ ρ z < 0)
    (hw : ∀ z ∈ frontier Ω, ρ z = 0 ∧ gradient ρ z = WallDepth.wallNormal dom z)
    (hx : x ∈ frontier Ω) (ho : x ∉ inlet c) :
    ∃ A : ℝ, ∀ᶠ y in 𝓝 x, y ∈ Ω → fderiv ℝ ρ y (m.Z y) ≤ A * (-ρ y) := by
  let v := fun z => fderiv ℝ ρ z (m.Z z)
  have hv : ContDiff ℝ ∞ v := (hρ.fderiv_right (m := ∞) (by simp)).clm_apply m.smooth
  obtain ⟨R,hR⟩ := dom.bounded.closure.subset_closedBall (0 : Plane)
  obtain ⟨B,hB⟩ := hv.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Plane) R) (isCompact_closedBall _ _)
  obtain ⟨C,_,hc⟩ := depth dom hx hρ hi (hw x hx)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((Signed.inlet_closed c).isOpen_compl.mem_nhds ho)
  refine ⟨B*C,?_⟩
  filter_upwards [hc,ball_mem_nhds x (half_pos hr)] with y hy hy'
  intro hm
  obtain ⟨z,hz,hz'⟩ := isClosed_frontier.exists_infDist_eq_dist dom.wall_ne y
  have hl : dist y z ≤ dist y x := hz' ▸ infDist_le_dist_of_mem hx
  have hn : z ∉ inlet c := by
    apply hb
    rw [mem_ball]
    refine (dist_triangle _ y _).trans_lt ?_
    rw [dist_comm z y]
    linarith only [hl,mem_ball.mp hy']
  have hs : v z ≤ 0 := off_inlet dom hY m hw hz hn
  have hu := hB.dist_le_mul (x := y) (hR (subset_closure hm)) (y := z) (hR hz.1)
  rw [Real.dist_eq,← hz'] at hu
  rw [mul_assoc]
  have h₁ : v y ≤ |v y - v z| := (show v y ≤ v y - v z by linarith only [hs]).trans (le_abs_self _)
  exact h₁.trans (hu.trans (mul_le_mul_of_nonneg_left (hy hm) B.coe_nonneg))

theorem no_contact {f : ℝ → ℝ} {A : ℝ} (ht : 0 < t) (hf : Differentiable ℝ f)
    (hn : ∀ s ∈ Ico 0 t, f s < 0)
    (hs : ∀ᶠ s in 𝓝 t, f s < 0 → deriv f s ≤ A * (-f s)) : f t < 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hs
  obtain ⟨s,hst,hts⟩ := exists_between (max_lt ht (sub_lt_self t hr))
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hst
  let g := fun z => Real.exp (A*z) * f z
  have hg (z) : HasDerivAt g (Real.exp (A*z)*A*f z + Real.exp (A*z)*deriv f z) z := by
    have hd := ((((hasDerivAt_id' z).const_mul A).exp).mul (hf z).hasDerivAt)
    rw [mul_one] at hd
    exact hd
  have ha : AntitoneOn g (Icc s t) := by
    have hgd : Differentiable ℝ g := fun z => (hg z).differentiableAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hgd.continuous.continuousOn
      hgd.differentiableOn ?_
    rw [interior_Icc]
    intro z hz
    have hzt : dist z t < r := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hz.2)]
      linarith only [hz.1,h₁]
    have hd := hb hzt (hn z ⟨(h₀.trans hz.1).le,hz.2⟩)
    rw [(hg z).deriv,mul_assoc,← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    rw [mul_neg] at hd
    linarith only [hd]
  have hneg : g t < 0 := (ha (left_mem_Icc.mpr hts.le) (right_mem_Icc.mpr hts.le)
    hts.le).trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) (hn s ⟨h₀.le,hts⟩))
  exact neg_of_mul_neg_right hneg (Real.exp_pos _).le

end SingleControl.ClearanceBridge
