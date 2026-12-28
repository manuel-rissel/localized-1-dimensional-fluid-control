module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSobolevReality
public import FlowAnalysis.SobolevSmoothReconstruction

@[expose] public section

/-!
# Actual smooth density in the real Fourier Sobolev space

We truncate the integral Fourier coefficients of the actual torus L2 class
on finite sets containing zero and invariant under frequency reflection.
Every truncation has every Sobolev order and retains actual almost-everywhere
reality. The proved smooth reconstruction therefore supplies a
real smooth periodic physical representative of each truncation.

Convergence is in the actual weighted Sobolev norm, by the finite-coordinate
approximation theorem for ell2 and the proved weighted Fourier isometry.
Thus the defined smooth physical closure equals the full set of
almost-everywhere real Sobolev fields, without a regularity assumption on
the field being approximated.
-/

noncomputable section

namespace FlowAnalysis.RealSobolevDensity

open Set Filter FourierLeray TorusFourier TorusSobolev TorusReal
open RealSmoothSobolev SobolevSmoothReconstruction
open scoped ENNReal Topology ComplexConjugate

/-- A finite cutoff containing the mean and both members of every frequency pair. -/
def symmetricSet (S : Finset Frequency) : Finset Frequency :=
  insert 0 (S ∪ S.image (fun k => -k))

theorem subset_symmetricSet (S : Finset Frequency) : S ⊆ symmetricSet S := by
  intro k hk
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hk)

theorem zero_mem_symmetricSet (S : Finset Frequency) : 0 ∈ symmetricSet S := by
  simp only [symmetricSet, Finset.mem_insert, true_or]

theorem neg_mem_symmetricSet (S : Finset Frequency) (k : Frequency) :
    -k ∈ symmetricSet S ↔ k ∈ symmetricSet S := by
  classical
  simp [symmetricSet, Finset.mem_image, neg_eq_iff_eq_neg, or_comm]

theorem symmetricSet_tendsto :
    Tendsto symmetricSet atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro S
  exact ⟨S, fun U hU => hU.trans (subset_symmetricSet U)⟩

/-- Finite Fourier synthesis in the genuine ell2 coefficient space. -/
def cutoff (S : Finset Frequency) (a : Frequency → Coefficient) : FourierL2 :=
  ∑ k ∈ S, lp.single 2 k (a k)

theorem cutoff_apply (S : Finset Frequency) (a : Frequency → Coefficient)
    (k : Frequency) : cutoff S a k = if k ∈ S then a k else 0 := by
  classical
  simp only [cutoff, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply,
    Finset.sum_pi_single]

/-- This is an actual torus L2 class, obtained by the inverse unitary transform. -/
def truncateL2 (S : Finset Frequency) (u : TorusL2) : TorusL2 :=
  fourier.symm (cutoff S (fourier u))

theorem truncateL2_fourier (S : Finset Frequency) (u : TorusL2)
    (k : Frequency) :
    fourier (truncateL2 S u) k = if k ∈ S then fourier u k else 0 := by
  rw [truncateL2, fourier.apply_symm_apply, cutoff_apply]

/-- Finite Fourier support gives every order, not merely the input order. -/
theorem truncateL2_hasOrder (s : ℝ) (S : Finset Frequency) (u : TorusL2) :
    HasOrder s (truncateL2 S u) := by
  classical
  have he : (fun k => (sobolevWeight s k : ℂ) • fourier (truncateL2 S u) k) =
      (cutoff S (fun k => (sobolevWeight s k : ℂ) • fourier u k) :
        Frequency → Coefficient) := by
    funext k
    rw [truncateL2_fourier, cutoff_apply]
    split_ifs <;> simp
  rw [HasOrder, he]
  exact lp.memℓp _

def truncate (s : ℝ) (S : Finset Frequency) (u : TorusL2) : Sobolev s :=
  ⟨truncateL2 S u, truncateL2_hasOrder s S u⟩

theorem truncate_weighted (s : ℝ) (S : Finset Frequency) (u : Sobolev s) :
    weighted s (truncate s S u.val) = cutoff S (weighted s u) := by
  classical
  apply lp.ext
  funext k
  rw [weighted_apply, cutoff_apply]
  change (sobolevWeight s k : ℂ) • fourier (truncateL2 S u.val) k = _
  rw [truncateL2_fourier, weighted_apply]
  split_ifs <;> simp

/-- The convergence uses the defining Hs norm, rather than only L2 convergence. -/
theorem truncate_tendsto (s : ℝ) (u : Sobolev s) :
    Tendsto (fun S => truncate s S u.val) atTop (𝓝 u) := by
  apply (weightedIsometry s).isometry.tendsto_nhds_iff.mpr
  have h : Tendsto (fun S => cutoff S (weighted s u)) atTop (𝓝 (weighted s u)) :=
    lp.hasSum_single (by norm_num) (weighted s u)
  change Tendsto (fun S => weighted s (truncate s S u.val)) atTop (𝓝 (weighted s u))
  simpa only [truncate_weighted] using h

/-- Reflection-invariant truncation preserves actual reality, by the integral
Fourier conjugation identity. -/
theorem symmetric_truncate_isReal (S : Finset Frequency) (u : TorusL2)
    (hu : IsReal u) : IsReal (truncateL2 (symmetricSet S) u) := by
  classical
  apply (isReal_iff_fourier _).mpr
  intro k i
  rw [truncateL2_fourier, truncateL2_fourier]
  by_cases hk : k ∈ symmetricSet S
  · rw [ite_eq_left hk, ite_eq_left ((neg_mem_symmetricSet S k).mpr hk)]
    exact (isReal_iff_fourier u).mp hu k i
  · rw [ite_eq_right hk, ite_eq_right (fun hn => hk ((neg_mem_symmetricSet S k).mp hn))]
    simp

/-- Keeping the zero frequency preserves the genuine spatial mean exactly. -/
theorem symmetric_truncate_mean (S : Finset Frequency) (u : TorusL2) :
    mean (truncateL2 (symmetricSet S) u) = mean u := by
  rw [← fourier_zero_eq_mean, ← fourier_zero_eq_mean, truncateL2_fourier,
    ite_eq_left (zero_mem_symmetricSet S)]

/-- Scalar frequency cutoff preserves the full Fourier solenoidality constraint. -/
theorem truncate_leray_fixed (S : Finset Frequency) (u : TorusL2)
    (hu : leray u = u) : leray (truncateL2 S u) = truncateL2 S u := by
  classical
  apply (leray_eq_self_iff _).mpr
  intro k
  rw [truncateL2_fourier]
  split_ifs
  · exact (leray_eq_self_iff u).mp hu k
  · simp only [frequencyDivergence, PiLp.zero_apply, mul_zero, Finset.sum_const_zero]

/-- The approximant is a literal real smooth periodic planar field. -/
def smoothApproximation (S : Finset Frequency) (u : TorusL2) : SmoothField :=
  ⟨physicalRepresentative (truncateL2 (symmetricSet S) u)
      (fun n => truncateL2_hasOrder n (symmetricSet S) u),
    physicalRepresentative_contDiff _ _, physicalRepresentative_periodic _ _⟩

/-- For real input the physical reconstruction is the exact Fourier cutoff
at every Sobolev order, with one physical field for all the orders. -/
theorem realize_smoothApproximation (m : ℕ) (S : Finset Frequency) (u : TorusL2)
    (hu : IsReal u) :
    realize m (smoothApproximation S u) = truncate (m : ℝ) (symmetricSet S) u :=
  physicalRepresentative_sobolev _ _ (symmetric_truncate_isReal S u hu) m

theorem mean_smoothApproximation (m : ℕ) (S : Finset Frequency) (u : TorusL2)
    (hu : IsReal u) :
    mean (realize m (smoothApproximation S u)).val = mean u := by
  rw [realize_smoothApproximation m S u hu]
  exact symmetric_truncate_mean S u

/-- The reconstructed approximants are pointwise divergence-free whenever
the initial L2 class is fixed by the genuine Leray projection. -/
theorem smoothApproximation_divergence (S : Finset Frequency) (u : TorusL2)
    (hu : IsReal u) (hp : leray u = u) (p : ℝ × ℝ) :
    PhysicalStress.divergence (smoothApproximation S u : (ℝ × ℝ) → (ℝ × ℝ)) p = 0 :=
  physicalRepresentative_divergence_zero _ _ (symmetric_truncate_isReal S u hu)
    (truncate_leray_fixed (symmetricSet S) u hp) p

theorem smoothApproximation_tendsto (m : ℕ) (u : Sobolev (m : ℝ))
    (hu : IsReal u.val) :
    Tendsto (fun S => realize m (smoothApproximation S u.val)) atTop (𝓝 u) := by
  simpa only [realize_smoothApproximation m _ _ hu, Function.comp_def] using
    (truncate_tendsto (m : ℝ) u).comp symmetricSet_tendsto

/-- Every almost-everywhere real Sobolev class lies in the actual smooth
physical closure, with no smoothness hypothesis on the class itself. -/
theorem mem_space_of_isReal (m : ℕ) (u : Sobolev (m : ℝ))
    (hu : IsReal u.val) : u ∈ RealSmoothSobolev.space m := by
  apply (smoothImage m).isClosed_topologicalClosure.mem_of_tendsto
    (smoothApproximation_tendsto m u hu)
  exact Eventually.of_forall (fun S => (smoothImage m).le_topologicalClosure
    ⟨smoothApproximation S u.val, rfl⟩)

/-- The definition by physical smooth closure agrees with actual a.e. reality. -/
theorem mem_space_iff_isReal (m : ℕ) (u : Sobolev (m : ℝ)) :
    u ∈ RealSmoothSobolev.space m ↔ IsReal u.val := by
  constructor
  · intro hu
    exact RealSobolevReality.space_isReal m ⟨u, hu⟩
  · exact mem_space_of_isReal m u

theorem space_eq_isReal (m : ℕ) :
    (RealSmoothSobolev.space m : Set (Sobolev (m : ℝ))) =
      {u | IsReal u.val} := by
  ext u
  exact mem_space_iff_isReal m u

theorem mem_space_iff_fourier (m : ℕ) (u : Sobolev (m : ℝ)) :
    u ∈ RealSmoothSobolev.space m ↔
      ∀ k i, conj (fourier u.val (-k) i) = fourier u.val k i :=
  (mem_space_iff_isReal m u).trans (isReal_iff_fourier u.val)

theorem exists_smooth_approximation (m : ℕ) (u : Sobolev (m : ℝ))
    (hu : IsReal u.val) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : SmoothField, ‖u - realize m v‖ < ε := by
  have hc := mem_space_of_isReal m u hu
  change u ∈ closure (Set.range (realize m)) at hc
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hc ε hε
  exact ⟨v, by simpa only [dist_eq_norm] using hv⟩

end FlowAnalysis.RealSobolevDensity
