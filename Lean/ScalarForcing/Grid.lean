module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Harmonic
public import ScalarForcing.PeriodComparison
public import ScalarForcing.Disk
public import ScalarForcing.Pairing

/-!
# Detecting the missing moment by analytic continuation

Consider the four infinite strips between the central square and its
periodic copies. They form a connected open set. The lift of each velocity
is analytic here, and the coordinates in the first term of the mixed
torque pairing record the genuine displacement across periods.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Detection
open Set Filter FlowAnalysis RealSmoothSobolev Periodization
open KillingRigidity DistributionAffine AdjointScalar DistributionRigidity
open DistributionNonlinear Disk PressureGrid
open scoped Topology

variable {D : Set P} {a : ℝ}

theorem analytic_vel (ha : 0 < a) {q : localTests D}
    (hq : tsupport (q : SchwartzMap P ℝ) ⊆ Metric.closedBall 0 a) :
    AnalyticOnNhd ℝ (vel q) (grid a) := by
  apply analytic_velocity _ (open_grid a)
  intro p hp
  change ∑ᶠ n : Lattice, (q : SchwartzMap P ℝ) (p + shift 1 n) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  by_contra hn
  have hb := hq (subset_tsupport _ hn)
  rw [Metric.mem_closedBall,dist_zero_right] at hb
  exact (grid_off ha hp n).not_ge hb

theorem analytic_cross (ha : 0 < a) {q : localTests D}
    (hq : tsupport (q : SchwartzMap P ℝ) ⊆ Metric.closedBall 0 a) :
    AnalyticOnNhd ℝ (cross q) (grid a) := by
  have hv := analytic_vel ha hq
  have h (b : P →L[ℝ] ℝ) := b.comp_analyticOnNhd
    (analytic_vel ha ((coord_support b q).trans hq))
  exact (((analyticOnNhd_fst.mul (e₁.comp_analyticOnNhd hv)).add
    (analyticOnNhd_snd.mul (e₂.comp_analyticOnNhd hv))).sub (h e₁)).sub (h e₂)

theorem analytic_poly (α β γ k : ℝ) :
    AnalyticOnNhd ℝ (polynomial α β γ k) (grid a) := by
  have hc (c : ℝ) : AnalyticOnNhd ℝ (fun _ : P => c) (grid a) := analyticOnNhd_const
  have h : AnalyticOnNhd ℝ radial (grid a) := by
    unfold radial
    simp only [div_eq_mul_inv]
    exact ((analyticOnNhd_fst.pow 2).add (analyticOnNhd_snd.pow 2)).mul (hc _)
  exact (((hc α).add ((hc β).mul analyticOnNhd_fst)).add
    ((hc γ).mul analyticOnNhd_snd)).add ((hc k).mul h)

theorem grid_polynomial (ha : 0 < a) (hs : a < 1/10) {q : localTests (region a)}
    (hq : tsupport (q : SchwartzMap P ℝ) ⊆ Metric.closedBall 0 (a/400))
    (hz : ∀ r : localTests (region a), D4 r → torque q r + torque r q = 0) :
    ∃ α β γ k : ℝ, EqOn (cross q) (polynomial α β γ k) (grid (a/400)) := by
  obtain ⟨α,β,γ,k,h⟩ := cross_eq ha q hz
  let x := a/300
  have hx : (x,(0:ℝ)) ∈ region a := by
    change ‖RotationPlane.E (x,0)‖ < a/200
    have ht : ‖RotationPlane.E (x,0)‖ = x := by
      have he : ‖RotationPlane.E (x,0)‖ ^ 2 = x ^ 2 := by simp [RotationPlane.norm_E_sq]
      exact (sq_eq_sq₀ (norm_nonneg _) (by unfold x; positivity)).mp he
    rw [ht]
    unfold x
    linarith
  have hg : (x,(0:ℝ)) ∈ grid (a/400) :=
    .inl (.inl (.inl ⟨⟨by unfold x; linarith,by unfold x; linarith⟩,trivial⟩))
  exact ⟨α,β,γ,k,(analytic_cross (by positivity) hq).eqOn_of_preconnected_of_eventuallyEq
    (analytic_poly _ _ _ _) (connected_grid (by linarith)) hg
      (Filter.eventuallyEq_of_mem ((isOpen_region a).mem_nhds hx) h)⟩


theorem vel_x (q : localTests D) (p : P) : vel q (p + (1,0)) = vel q p := by
  simpa only [shift,Int.cast_one,one_mul,Int.cast_zero] using
    periodic (velocity (per D q)) p (1,0)

theorem vel_y (q : localTests D) (p : P) : vel q (p + (0,1)) = vel q p := by
  simpa only [shift,Int.cast_one,one_mul,Int.cast_zero] using
    periodic (velocity (per D q)) p (0,1)

/-- In a region of agreement of the stream identity, the two period
differences imply the skew-matrix relation for the actual velocity. -/
theorem compare_periods {q : localTests D} {α β γ k : ℝ}
    (he : EqOn (cross q) (polynomial α β γ k) (grid a))
    (p : P) (hp : p ∈ Ioo a (1/2) ×ˢ Ioo a (1/2)) (v : P) :
    PeriodComparison.skew k v = -(fderiv ℝ (vel q) p (PeriodComparison.skew 1 v)) := by
  have h := PeriodComparison.differences (a := a) (Y := vel q)
    (R := fun x => (vel (coord e₁ q) x).1) (S := fun x => (vel (coord e₂ q) x).2)
    (α := α) (β := β) (γ := γ) (k := k)
    (fun x => ⟨vel_x q x,congrArg Prod.fst (vel_x _ x),congrArg Prod.snd (vel_x _ x)⟩)
    (fun x => ⟨vel_y q x,congrArg Prod.fst (vel_y _ x),congrArg Prod.snd (vel_y _ x)⟩)
    (fun _ hx => he hx)
  exact PeriodComparison.compare_matrix (Y := vel q)
    (fun x => velocity_div (per D q) x) h hp v

theorem constant_collar (ha : 0 < a) (hs : a < 1/10) {q : localTests (region a)}
    (hq : tsupport (q : SchwartzMap P ℝ) ⊆ Metric.closedBall 0 (a/400))
    (hz : ∀ r : localTests (region a), D4 r → torque q r + torque r q = 0) :
    ∃ c : P, ∀ p : P, a/400 < ‖p‖ → ‖p‖ < 1/2 → vel q p = c := by
  obtain ⟨α,β,γ,k,h⟩ := grid_polynomial ha hs hq hz
  have hsmall : a/400 < 1/10 := by linarith
  have hY := analytic_vel (by positivity) hq
  have hL := PeriodComparison.constant_derivative hsmall hY (compare_periods h)
  obtain ⟨c,hc⟩ := PeriodComparison.constant_of_periodic hsmall hY (vel_x q) (vel_y q) hL
  exact ⟨c,fun p h₁ h₂ => hc p (collar h₁ h₂)⟩

end ControlFoundations.ScalarForcing.Detection
