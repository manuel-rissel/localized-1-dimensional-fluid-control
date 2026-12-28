module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicSourceLift
public import FlowAnalysis.PhysicalMean
public import FlowAnalysis.PuncturedTorus

@[expose] public section

/-!
# A support-preserving lift in a small quotient coordinate chart

The plane has its existing product norm.  Fix `0 < r < R < 1/2` and a
smooth periodic vector field whose descended quotient field has topological
support inside the image of the closed `r`-ball about the origin.  A fixed
smooth cutoff, equal to one on that closed ball and supported in the closed
`(r+R)/2`-ball, gives a compact planar lift with topological support in the
open `R`-ball.  Its actual lattice periodization is exactly the input field.

The equality uses the actual quotient fibers and the proved
support-margin periodization lemma.  It does not assert that an arbitrary
quotient chart is an isometry.  General lattice unfolding identifies the
planar integral with the physical mean and then the normalized quotient
Haar mean.  The construction also preserves joint smoothness in parameters.
-/

noncomputable section

namespace FlowAnalysis.LocalizedPeriodicLift

open Set MeasureTheory Periodization LocalCoreTransport PeriodicVortices
open LocalTorusForcing TorusFourier PhysicalMean

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {r R : ℝ}

/-- The intermediate outer radius leaves a strict support margin inside
the requested open planar region. -/
def cutoff (hr : 0 < r) (hrR : r < R) : ContDiffBump (0 : Plane) where
  rIn := r
  rOut := (r + R) / 2
  rIn_pos := hr
  rIn_lt_rOut := by linarith

theorem cutoff_support_norm (hr : 0 < r) (hrR : r < R) (p : Plane)
    (hp : cutoff hr hrR p ≠ 0) : ‖p‖ ≤ (r + R) / 2 := by
  have h := subset_tsupport (cutoff hr hrR) hp
  rw [(cutoff hr hrR).tsupport_eq] at h
  simpa only [Metric.mem_closedBall, dist_zero_right, cutoff] using h

def liftVector (hr : 0 < r) (hrR : r < R) (H : Plane → Plane) (p : Plane) : Plane :=
  cutoff hr hrR p • H p

/-- For fixed chart radii the same lift is linear in the input field, so it
can be applied to an entire finite family without choosing new cutoffs. -/
def liftLinear (hr : 0 < r) (hrR : r < R) :
    (Plane → Plane) →ₗ[ℝ] (Plane → Plane) where
  toFun := liftVector hr hrR
  map_add' H K := by
    funext p
    exact smul_add (cutoff hr hrR p) (H p) (K p)
  map_smul' c H := by
    funext p
    exact smul_comm (cutoff hr hrR p) c (H p)

theorem liftVector_contDiff (hr : 0 < r) (hrR : r < R) {H : Plane → Plane}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (liftVector hr hrR H) :=
  (cutoff hr hrR).contDiff.smul hH

theorem liftVector_tsupport_subset_cutoff (hr : 0 < r) (hrR : r < R)
    (H : Plane → Plane) : tsupport (liftVector hr hrR H) ⊆ tsupport (cutoff hr hrR) := by
  apply closure_mono
  intro p hp
  by_contra hn
  apply hp
  simp only [liftVector, Function.notMem_support.mp hn, zero_smul]

theorem liftVector_tsupport_subset_closedBall (hr : 0 < r) (hrR : r < R)
    (H : Plane → Plane) :
    tsupport (liftVector hr hrR H) ⊆ Metric.closedBall (0 : Plane) ((r + R) / 2) := by
  have h := liftVector_tsupport_subset_cutoff hr hrR H
  rw [(cutoff hr hrR).tsupport_eq] at h
  simpa only [cutoff] using h

theorem liftVector_tsupport_subset_ball (hr : 0 < r) (hrR : r < R)
    (H : Plane → Plane) : tsupport (liftVector hr hrR H) ⊆ Metric.ball (0 : Plane) R := by
  intro p hp
  have h := liftVector_tsupport_subset_closedBall hr hrR H hp
  change dist p 0 ≤ (r + R) / 2 at h
  change dist p 0 < R
  linarith

theorem liftVector_hasCompactSupport (hr : 0 < r) (hrR : r < R)
    (H : Plane → Plane) : HasCompactSupport (liftVector hr hrR H) :=
  (cutoff hr hrR).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (liftVector_tsupport_subset_cutoff hr hrR H)

theorem liftVector_joint_contDiff (hr : 0 < r) (hrR : r < R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Plane → Plane} (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : E × Plane => liftVector hr hrR (H p.1) p.2) :=
  ((cutoff hr hrR).contDiff.comp contDiff_snd).smul hH

/-- At every point where the periodic field is nonzero, its quotient support
supplies a representative in the inner ball.  Only the zero lattice
translate of the cutoff contributes at this representative. -/
theorem periodize_cutoff_eq_one_of_ne_zero (hr : 0 < r) (hrR : r < R)
    (hR : R < 1 / 2) (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p)
    (hs : tsupport (quotient H hH hp) ⊆ toTorus '' Metric.closedBall (0 : Plane) r)
    (p : Plane) (hnot : H p ≠ 0) : periodize 1 (cutoff hr hrR) p = 1 := by
  have hqnot : quotient H hH hp (toTorus p) ≠ 0 := by
    simpa only [quotient_toTorus] using hnot
  obtain ⟨q, hq, heq⟩ := hs (subset_tsupport (quotient H hH hp) hqnot)
  obtain ⟨n, rfl⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles p q).mp heq.symm
  rw [periodize_shift]
  have hqn : ‖q‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hq
  rw [periodize_eq_of_support_margin zero_lt_one (cutoff_support_norm hr hrR) q
    (by linarith)]
  exact (cutoff hr hrR).one_of_mem_closedBall hq

/-- Exact reconstruction of the given periodic field by the small supported
planar lift.  Periodic multiplication is pulled through the lattice sum;
the cutoff sum is needed only where the input field is nonzero. -/
theorem periodize_liftVector (hr : 0 < r) (hrR : r < R) (hR : R < 1 / 2)
    (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p)
    (hs : tsupport (quotient H hH hp) ⊆ toTorus '' Metric.closedBall (0 : Plane) r) :
    periodizeVector 1 (liftVector hr hrR H) = H := by
  funext p
  have hfirst : periodize 1 (fun q => (liftVector hr hrR H q).1) p =
      periodize 1 (cutoff hr hrR) p * (H p).1 :=
    LocalCoreTransport.periodize_mul_periodic 1 (cutoff hr hrR) (fun q => (H q).1)
      (fun q n => congrArg Prod.fst (hp q n)) p
  have hsecond : periodize 1 (fun q => (liftVector hr hrR H q).2) p =
      periodize 1 (cutoff hr hrR) p * (H p).2 :=
    LocalCoreTransport.periodize_mul_periodic 1 (cutoff hr hrR) (fun q => (H q).2)
      (fun q n => congrArg Prod.snd (hp q n)) p
  by_cases hnot : H p = 0
  · apply Prod.ext
    · change periodize 1 (fun q => (liftVector hr hrR H q).1) p = (H p).1
      rw [hfirst, hnot]
      simp
    · change periodize 1 (fun q => (liftVector hr hrR H q).2) p = (H p).2
      rw [hsecond, hnot]
      simp
  · have hone := periodize_cutoff_eq_one_of_ne_zero hr hrR hR H hH hp hs p hnot
    apply Prod.ext
    · change periodize 1 (fun q => (liftVector hr hrR H q).1) p = (H p).1
      rw [hfirst, hone, one_mul]
    · change periodize 1 (fun q => (liftVector hr hrR H q).2) p = (H p).2
      rw [hsecond, hone, one_mul]

theorem liftVector_integrable (hr : 0 < r) (hrR : r < R) {H : Plane → Plane}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) : Integrable (liftVector hr hrR H) :=
  (liftVector_contDiff hr hrR hH).continuous.integrable_of_hasCompactSupport
    (liftVector_hasCompactSupport hr hrR H)

/-- General compact-packet unfolding identifies the integral with the
physical mean; no extra hypothesis about vanishing integrals is used. -/
theorem integral_liftVector_eq_physicalMean (hr : 0 < r) (hrR : r < R)
    (hR : R < 1 / 2) (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p)
    (hs : tsupport (quotient H hH hp) ⊆ toTorus '' Metric.closedBall (0 : Plane) r) :
    (∫ p, liftVector hr hrR H p) = physicalMean H := by
  have hperiod := periodize_liftVector hr hrR hR H hH hp hs
  have hc := liftVector_hasCompactSupport hr hrR H
  have hcont := (liftVector_contDiff hr hrR hH).continuous
  have hi := liftVector_integrable hr hrR hH
  apply Prod.ext
  · rw [fst_integral hi, physicalMean_fst H hH.continuous]
    change (∫ p, (liftVector hr hrR H p).1) =
      ∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), (H p).1
    have h := PeriodizationUnfolding.integral_periodize_closedCell hcont.fst
      (compactSupport_first hc) 0 0
    have heq : periodize 1 (fun q => (liftVector hr hrR H q).1) = fun q => (H q).1 :=
      congrArg (fun f => fun q => (f q).1) hperiod
    simpa only [zero_add, heq] using h.symm
  · rw [snd_integral hi, physicalMean_snd H hH.continuous]
    change (∫ p, (liftVector hr hrR H p).2) =
      ∫ p in Icc ((0 : ℝ), (0 : ℝ)) (1, 1), (H p).2
    have h := PeriodizationUnfolding.integral_periodize_closedCell hcont.snd
      (compactSupport_second hc) 0 0
    have heq : periodize 1 (fun q => (liftVector hr hrR H q).2) = fun q => (H q).2 :=
      congrArg (fun f => fun q => (f q).2) hperiod
    simpa only [zero_add, heq] using h.symm

theorem integral_liftVector_eq_haar (hr : 0 < r) (hrR : r < R) (hR : R < 1 / 2)
    (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p)
    (hs : tsupport (quotient H hH hp) ⊆ toTorus '' Metric.closedBall (0 : Plane) r) :
    (∫ p, liftVector hr hrR H p) = ∫ q : Torus, quotient H hH hp q :=
  (integral_liftVector_eq_physicalMean hr hrR hR H hH hp hs).trans
    (physicalMean_eq_haar H hH hp)

theorem integral_liftVector_eq_zero (hr : 0 < r) (hrR : r < R) (hR : R < 1 / 2)
    (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p)
    (hs : tsupport (quotient H hH hp) ⊆ toTorus '' Metric.closedBall (0 : Plane) r)
    (hmean : (∫ q : Torus, quotient H hH hp q) = 0) :
    (∫ p, liftVector hr hrR H p) = 0 :=
  (integral_liftVector_eq_haar hr hrR hR H hH hp hs).trans hmean

/-- A single explicit compact planar field simultaneously has the requested
support, reconstructs the periodic input exactly, and preserves its mean. -/
theorem exists_lift (hr : 0 < r) (hrR : r < R) (hR : R < 1 / 2)
    (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p)
    (hs : tsupport (quotient H hH hp) ⊆ toTorus '' Metric.closedBall (0 : Plane) r) :
    ∃ g : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Metric.ball (0 : Plane) R ∧ periodizeVector 1 g = H ∧
      Integrable g ∧ (∫ p, g p) = ∫ q : Torus, quotient H hH hp q :=
  ⟨liftVector hr hrR H, liftVector_contDiff hr hrR hH,
    liftVector_hasCompactSupport hr hrR H, liftVector_tsupport_subset_ball hr hrR H,
    periodize_liftVector hr hrR hR H hH hp hs, liftVector_integrable hr hrR hH,
    integral_liftVector_eq_haar hr hrR hR H hH hp hs⟩

end FlowAnalysis.LocalizedPeriodicLift
