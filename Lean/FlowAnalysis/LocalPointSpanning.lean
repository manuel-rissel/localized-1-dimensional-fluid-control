module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GlobalVectorCalculus
public import FlowAnalysis.ActuatorMean
public import FlowAnalysis.ActuatorLocalization
public import FlowAnalysis.PuncturedLattice

@[expose] public section

/-!
# Local solenoidal fields with an arbitrary prescribed point value

An explicit compactly supported stream function agrees with the required
affine function near the chosen point.  Its rotated gradient is genuinely
smooth, divergence free, and of zero integral.  Its periodization retains
the chosen point value when the support radius is smaller than a period.
This proves the inside-control-region case of the construction's pointwise
spanning argument by an actual construction.
-/

noncomputable section

namespace FlowAnalysis.LocalPointSpanning

open Set Filter MeasureTheory
open scoped Topology
open Concentration Periodization PeriodicVortices PhysicalStress
open LocalCoreTransport GlobalVectorCalculus CoreTransportSobolev TorusSobolev

abbrev Plane := ℝ × ℝ

def streamField (ψ : Plane → ℝ) (p : Plane) : Plane :=
  (-directional ψ (0, 1) p, directional ψ (1, 0) p)

theorem streamField_contDiff {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (streamField ψ) :=
  (directional_contDiff hψ (0, 1)).neg.prodMk (directional_contDiff hψ (1, 0))

theorem streamField_divergence {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (p : Plane) : divergence (streamField ψ) p = 0 := by
  change fderiv ℝ (fun q => -directional ψ (0, 1) q) p (1, 0) +
    directional (directional ψ (1, 0)) (0, 1) p = 0
  rw [fderiv_fun_neg, neg_apply]
  change -directional (directional ψ (0, 1)) (1, 0) p +
    directional (directional ψ (1, 0)) (0, 1) p = 0
  rw [directional_commute hψ]
  exact neg_add_cancel _

theorem streamField_tsupport_subset (ψ : Plane → ℝ) :
    tsupport (streamField ψ) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro p hp
  by_contra hn
  have hz := fderiv_of_notMem_tsupport ℝ hn
  exact hp (by simp [streamField, directional, hz])

theorem streamField_hasCompactSupport {ψ : Plane → ℝ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (streamField ψ) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (streamField_tsupport_subset ψ)

theorem streamField_integrals_zero {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    (∫ p, (streamField ψ p).1) = 0 ∧ (∫ p, (streamField ψ p).2) = 0 := by
  constructor
  · change (∫ p, -fderiv ℝ ψ p (0, 1)) = 0
    rw [integral_neg, CompactMomentum.directional_derivative_integral_zero
      ψ (hψ.of_le (by simp)) hc (0, 1), neg_zero]
  · exact CompactMomentum.directional_derivative_integral_zero
      ψ (hψ.of_le (by simp)) hc (1, 0)

def affineStream (x v : Plane) (p : Plane) : ℝ :=
  v.2 * (p.1 - x.1) - v.1 * (p.2 - x.2)

theorem affineStream_contDiff (x v : Plane) : ContDiff ℝ (⊤ : ℕ∞) (affineStream x v) := by
  unfold affineStream
  fun_prop

theorem affineStream_hasFDerivAt (x v p : Plane) :
    HasFDerivAt (affineStream x v)
      (v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
        v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  change HasFDerivAt (fun q => v.2 * (q.1 - x.1) - v.1 * (q.2 - x.2)) _ p
  simpa only [sub_zero, smul_eq_mul] using
    (((hasFDerivAt_fst (p := p)).fun_sub (hasFDerivAt_const x.1 p)).const_mul v.2).fun_sub
      (((hasFDerivAt_snd (p := p)).fun_sub (hasFDerivAt_const x.2 p)).const_mul v.1)

def cutoffStream {x : Plane} (b : ContDiffBump x) (v : Plane) (p : Plane) : ℝ :=
  b p * affineStream x v p

theorem cutoffStream_contDiff {x : Plane} (b : ContDiffBump x) (v : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffStream b v) := b.contDiff.mul (affineStream_contDiff x v)

theorem cutoffStream_hasCompactSupport {x : Plane} (b : ContDiffBump x) (v : Plane) :
    HasCompactSupport (cutoffStream b v) := b.hasCompactSupport.mul_right

theorem cutoffStream_tsupport_subset {x : Plane} (b : ContDiffBump x) (v : Plane) :
    tsupport (cutoffStream b v) ⊆ Metric.closedBall x b.rOut := by
  exact tsupport_mul_subset_left.trans b.tsupport_eq.subset

/-- The cutoff is identically one on an actual neighborhood, so the
derivative at its center is the prescribed affine derivative. -/
theorem cutoffStream_field_at_center {x : Plane} (b : ContDiffBump x) (v : Plane) :
    streamField (cutoffStream b v) x = v := by
  have heq : cutoffStream b v =ᶠ[𝓝 x] affineStream x v := by
    filter_upwards [b.eventuallyEq_one] with p hp
    simp [cutoffStream, hp]
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  ext <;> simp [streamField, directional, hd, (affineStream_hasFDerivAt x v x).fderiv]

/-- A support radius below the period excludes every nonzero lattice
translate at the center.  The center need not be the coordinate origin. -/
theorem periodize_eq_at_center {L R : ℝ} (hL : 0 < L) (hR : R < L)
    {x : Plane} {f : Plane → ℝ} (hs : tsupport f ⊆ Metric.closedBall x R) :
    periodize L f x = f x := by
  unfold periodize
  rw [finsum_eq_single (fun n : Lattice => f (x + shift L n)) (0 : Lattice)]
  · simp
  · intro n hn
    by_contra h
    have hdist := hs (subset_tsupport f h)
    have hb : ‖shift L n‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    exact (not_lt_of_ge (PuncturedLattice.norm_shift_ge_period hL hn)) (hb.trans_lt hR)

theorem periodizeVector_eq_at_center {L R : ℝ} (hL : 0 < L) (hR : R < L)
    {x : Plane} {f : Plane → Plane} (hs : tsupport f ⊆ Metric.closedBall x R) :
    periodizeVector L f x = f x := by
  apply Prod.ext
  · exact periodize_eq_at_center hL hR ((ViscousProfiles.tsupport_first_subset f).trans hs)
  · exact periodize_eq_at_center hL hR ((ViscousProfiles.tsupport_second_subset f).trans hs)

theorem support_bound_of_closedBall {x : Plane} {R : ℝ} {f : Plane → Plane}
    (hs : tsupport f ⊆ Metric.closedBall x R) :
    ∀ p, f p ≠ 0 → ‖p‖ ≤ R + ‖x‖ := by
  intro p hp
  have hd : ‖p - x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hs (subset_tsupport f hp)
  have hb := norm_add_le (p - x) x
  rw [sub_add_cancel] at hb
  exact hb.trans (add_le_add hd le_rfl)

/-- The explicitly constructed compact field and its true periodization
have all required local geometric properties and the prescribed value. -/
theorem exists_compact_solenoidal_periodized_value {O : Set Plane} (hO : IsOpen O)
    {x : Plane} (hx : x ∈ O) (v : Plane) :
    ∃ f : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ p, divergence f p = 0) ∧
      (∫ p, (f p).1) = 0 ∧ (∫ p, (f p).2) = 0 ∧
      periodizeVector 1 f x = v ∧
      ContDiff ℝ (⊤ : ℕ∞) (periodizeVector 1 f) ∧
      (∀ p, divergence (periodizeVector 1 f) p = 0) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hx
  let r := min ε 1 / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r < ε := by
    have := min_le_left ε 1
    dsimp [r]
    linarith
  have hr1 : r < 1 := by
    have := min_le_right ε 1
    dsimp [r]
    linarith
  let b : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  let ψ := cutoffStream b v
  let f := streamField ψ
  have hψ := cutoffStream_contDiff b v
  have hψc := cutoffStream_hasCompactSupport b v
  have hf := streamField_contDiff hψ
  have hfc := streamField_hasCompactSupport hψc
  have hs : tsupport f ⊆ Metric.closedBall x r :=
    (streamField_tsupport_subset ψ).trans (cutoffStream_tsupport_subset b v)
  have hfd := streamField_divergence hψ
  have hm := streamField_integrals_zero hψ hψc
  refine ⟨f, hf, hfc, ?_, hfd, hm.1, hm.2, ?_,
    periodizeVector_contDiff_of_compact zero_lt_one hfc hf, ?_⟩
  · intro p hp
    apply hball
    exact lt_of_le_of_lt (hs hp) hrε
  · rw [periodizeVector_eq_at_center zero_lt_one hr1 hs]
    exact cutoffStream_field_at_center b v
  · exact VortexTransport.divergence_periodizeVector_zero zero_lt_one hf
      (support_bound_of_closedBall hs) hfd

end FlowAnalysis.LocalPointSpanning
