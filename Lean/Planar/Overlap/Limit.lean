module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.Uniform

/-!
# The shrinking lens argument, strong H² convergence on the physical plane

The support bound is uniform in t. It permits the passage from uniform
convergence of each derivative to convergence of its squared L² integral.
We sum over the three entries of the symmetric tensor, counting the mixed
entry twice, and over the value, gradient and full Hessian.
-/
@[expose] public noncomputable section
namespace Planar.Overlap
open Filter Set MeasureTheory FlowAnalysis
open FlowAnalysis.Concentration FlowAnalysis.Periodization FlowAnalysis.PeriodicConvolution
open scoped Topology
set_option maxHeartbeats 1500000

variable {s : ℝ} {n : Plane} {φ : Plane → ℝ}

/-- First form the original weighted average of the two translates about y.
The convolution defining `average` uses p = x − y instead. -/
theorem average_eq_integral (s : ℝ) (n : Plane) (t : ℝ) (φ : Plane → ℝ)
    (j : Entry) (x : Plane) :
    average s n t φ j x =
      -(∫ y, φ y * mixed s n t j (x-y)) / (2 * t^2 * mass s n t) := by
  change (∫ y, φ (x-y) * kernel s n t j y) = _
  rw [← integral_sub_left_eq_self (fun y => φ (x-y) * kernel s n t j y) volume x]
  simp only [sub_sub_self,kernel,← mul_div_assoc,mul_neg,integral_div,integral_neg]

theorem integrable_weighted_mixed (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (s : ℝ) (n : Plane) (t : ℝ) (j : Entry) (x : Plane) :
    Integrable (fun y => φ y * mixed s n t j (x-y)) := by
  have hp : Continuous (fun p : Plane => projection p j) := by
    cases j <;> simp only [projection] <;> fun_prop
  have hm : Continuous (mixed s n t j) := by
    rw [show mixed s n t j = fun p =>
      2 * weight s n t p * (projection p j - t^2 * projection n j) from
          funext (mixed_formula s n t j)]
    exact (continuous_const.mul (weight_continuous s n t)).mul (hp.sub continuous_const)
  exact (hφ.mul (hm.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hc.mul_right

theorem mixed_translated (s : ℝ) (n : Plane) (t : ℝ) (j : Entry) (x y : Plane) :
    mixed s n t j (x-y) = LensRotation.mixedEntry j
      (Cutoff.smallW s (x - (y + t • n))) (Cutoff.smallW s (x - (y - t • n))) := by
  simp only [mixed,sub_add_eq_sub_sub,sub_sub_eq_add_sub]
  rw [sub_add_eq_add_sub]

private theorem disk_add {x y : Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : sq x < a^2) (hy : sq y < b^2) : sq (x+y) < (a+b)^2 := by
  have h₀ : 0 ≤ sq y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₁ : sq x * sq y < a^2 * b^2 :=
    (mul_le_mul_of_nonneg_right hx.le h₀).trans_lt
      (mul_lt_mul_of_pos_left hy (by positivity))
  have h₂ : x.1*y.1 + x.2*y.2 < a*b := by
    by_contra! h
    have h₂' := pow_le_pow_left₀ (show 0 ≤ a*b by positivity) h 2
    unfold sq at h₁
    nlinarith [sq_nonneg (x.1*y.2 - x.2*y.1)]
  simp only [sq,Prod.fst_add,Prod.snd_add] at hx hy ⊢
  nlinarith

/-- Both vortex centres stay in the disk of radius ρ. -/
theorem centres_in_disk {y z : Plane} {ρ r t : ℝ} (hn : sq n = 1) (ht : 0 < t)
    (hts : t < s) (hsr : s < r) (hr : r < ρ) (hy : sq (y-z) < (ρ-r)^2) :
    sq (y+t • n-z) < ρ^2 ∧ sq (y-t • n-z) < ρ^2 := by
  have h : sq (t • n) < r^2 := by
    rw [show sq (t • n) = t^2 * sq n by simp [sq]; ring,hn,mul_one]
    exact pow_lt_pow_left₀ (hts.trans hsr) ht.le (by decide : (2:ℕ) ≠ 0)
  have h' : sq (-(t • n)) < r^2 := by simpa [sq] using h
  have aux := disk_add (sub_pos.mpr hr) (ht.trans (hts.trans hsr)) hy (y := t • n) h
  have aux' := disk_add (sub_pos.mpr hr) (ht.trans (hts.trans hsr)) hy h'
  rw [sub_add_cancel] at aux aux'
  rw [show y+t • n-z = y-z+t • n by abel,show y-t • n-z = y-z+ -(t • n) by abel]
  exact ⟨aux,aux'⟩

/-- The translated stress stays in the disk of radius ρ−r+s. -/
theorem translated_support {x y z : Plane} {ρ r t : ℝ} (hn : sq n = 1) (hs : 0 < s)
    (hr : r < ρ) (hy : sq (y-z) < (ρ-r)^2) (j : Entry)
    (hm : mixed s n t j (x-y) ≠ 0) : sq (x-z) < (ρ-r+s)^2 := by
  have hw : weight s n t (x-y) ≠ 0 := fun h => hm (by simp [mixed_formula,h])
  have h := disk_add (sub_pos.mpr hr) hs hy
    ((overlap hn hw).trans_le (sub_le_self _ (sq_nonneg _)))
  rwa [show y-z+(x-y) = x-z by abel] at h

theorem average_smooth (hn : sq n = 1) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (s t : ℝ) (j : Entry) :
    ContDiff ℝ (⊤ : ℕ∞) (average s n t φ j) :=
  contDiff_testConvolution hc hφ (kernel_integrable hn s t j)

theorem common_support (hn : sq n = 1) (hs : 0 < s) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, ∀ j : Entry, ∀ vs : List Plane, ∀ x : Plane, B < ‖x‖ →
      directionalWord vs (target n φ j) x = 0 ∧
      ∀ t, directionalWord vs (average s n t φ j) x = 0 := by
  obtain ⟨B,hB⟩ := exists_support_bound hc
  refine ⟨B+s,?_⟩
  intro j vs x hx
  constructor
  · have h : ∀ p, target n φ j p ≠ 0 → ‖p‖ ≤ B+s := by
      intro p hp
      exact (hB p (mul_ne_zero_iff.mp hp).1).trans (le_add_of_nonneg_right hs.le)
    exact by_contra fun h' => (not_le.mpr hx) (support_bound_directionalWord h vs x h')
  · intro t
    have hK : ∀ p, kernel s n t j p ≠ 0 → ‖p‖ ≤ s := by
      intro p hp
      exact (kernel_support hn s t j p hp).trans
        (Real.sqrt_le_iff.mpr ⟨hs.le,sub_le_self _ (sq_nonneg _)⟩)
    by_contra h
    exact (not_le.mpr hx)
      (support_bound_directionalWord (support_bound_testConvolution hB hK) vs x h)

private theorem target_smooth (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (n : Plane) (j : Entry) :
    ContDiff ℝ (⊤ : ℕ∞) (target n φ j) := hφ.mul contDiff_const

def derivativeError (vs : List Plane) (f g : Plane → ℝ) (x : Plane) : ℝ :=
  ‖directionalWord vs f x - directionalWord vs g x‖^2

private theorem derivativeError_continuous (hn : sq n = 1) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (s t : ℝ) (j : Entry) (vs : List Plane) :
    Continuous (derivativeError vs (average s n t φ j) (target n φ j)) :=
  ((contDiff_directionalWord (average_smooth hn hc hφ s t j) vs).continuous.sub
    (contDiff_directionalWord (target_smooth hφ n j) vs).continuous).norm.pow 2

theorem derivativeError_integrable (hn : sq n = 1) (hs : 0 < s) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (t : ℝ) (j : Entry) (vs : List Plane) :
    Integrable (derivativeError vs (average s n t φ j) (target n φ j)) := by
  obtain ⟨B,hB⟩ := common_support hn hs hc
  apply (derivativeError_continuous hn hc hφ s t j vs).integrable_of_hasCompactSupport
  apply hasCompactSupport_of_support_bound (B := B)
  intro x hx
  by_contra h
  obtain ⟨h₁,h₂⟩ := hB j vs x (lt_of_not_ge h)
  exact hx (by simp [derivativeError,h₁,h₂])

/-- Strong convergence for each word of actual directional derivatives,
in every order, with Lebesgue measure on the entire plane. -/
theorem derivative_L2 (hn : sq n = 1) (hs : 0 < s) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j : Entry) (vs : List Plane) :
    Tendsto (fun t => ∫ x, derivativeError vs (average s n t φ j) (target n φ j) x)
      (𝓝[<] s) (𝓝 0) := by
  have hu := derivative_uniform hn hs hc hφ j vs
  obtain ⟨B,hB⟩ := common_support hn hs hc
  let E := Metric.closedBall (0 : Plane) B
  have hE : IsCompact E := isCompact_closedBall _ _
  have hi : Integrable (E.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hE.measurableSet).mpr (integrableOn_const hE.measure_lt_top.ne)
  suffices h : Tendsto (fun t => ∫ x, derivativeError vs (average s n t φ j) (target n φ j) x)
      (𝓝[<] s) (𝓝 (∫ _x : Plane, (0:ℝ))) by simpa using h
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun t => (derivativeError_integrable hn hs hc hφ t j vs).aestronglyMeasurable)
    ?_ hi ?_
  · filter_upwards [Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one] with t ht
    filter_upwards with x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,derivativeError,Real.norm_of_nonneg (sq_nonneg _)]
      have h := ht x
      rw [dist_comm,dist_eq_norm] at h
      exact pow_le_one₀ (norm_nonneg _) h.le
    · have h : B < ‖x‖ := by simpa [E,Metric.mem_closedBall] using hx
      obtain ⟨h₁,h₂⟩ := hB j vs x h
      simp [derivativeError,h₁,h₂,indicator_of_notMem hx]
  · filter_upwards with x
    simpa only [derivativeError,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      (((hu.tendsto_at x).sub (tendsto_const_nhds
        (x := directionalWord vs (target n φ j) x))).norm.pow 2)

abbrev JetIndex := Unit ⊕ (Fin 2 ⊕ (Fin 2 × Fin 2))

def axis (i : Fin 2) : Plane := if i = 0 then (1,0) else (0,1)

def directions : JetIndex → List Plane
  | .inl _ => []
  | .inr (.inl i) => [axis i]
  | .inr (.inr (i,j)) => [axis i,axis j]

def multiplicity : Entry → ℝ
  | .ne => 2
  | _ => 1

/-- The inhomogeneous H² distance for smooth compactly supported symmetric
tensor fields, with Frobenius norms for the tensor and both derivatives. -/
def h2Distance (F G : Entry → Plane → ℝ) : ℝ :=
  Real.sqrt (∑ j : Entry, multiplicity j *
    ∑ i : JetIndex, ∫ x, derivativeError (directions i) (F j) (G j) x)

/-- The full H² limit of the averaged mixed tensor in the shrinking lens argument.
Take s = a/1000 for the third summand of (2.1). -/
theorem overlap_tensor_limit (hn : sq n = 1) (hs : 0 < s) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Tendsto (fun t => h2Distance (average s n t φ) (target n φ)) (𝓝[<] s) (𝓝 0) := by
  have h (j : Entry) := (tendsto_finsetSum Finset.univ
    (fun i _ => derivative_L2 hn hs hc hφ j (directions i))).const_mul (multiplicity j)
  simpa [h2Distance] using (tendsto_finsetSum Finset.univ (fun j _ => h j)).sqrt

end Planar.Overlap
