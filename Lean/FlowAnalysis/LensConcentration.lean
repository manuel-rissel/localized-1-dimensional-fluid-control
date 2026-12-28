module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LensKernel
public import FlowAnalysis.Concentration
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Concrete concentration of the normalized lens stress

This module connects the actual vortex-derived scalar entries in
`LensKernel.lean` to the actual Bochner-convolution theorems in
`Concentration.lean`. No kernel integrability, support, total-variation, or
mass-convergence assumption is left in the final results: all are proved from
the radius `R > 0`, admissibility `0 < η < R/4`, and `η → 0`.

The basis is fixed as `n = (1,0)`, `e = (0,1)`. The three independent entries
of the symmetric stress are `nn`, `ee`, and `ne`, and their limiting masses are
respectively `0`, `-1`, and `0`. Thus the concrete limit has the entries of
`-e ⊗ e`. The spatial product norm is the maximum of the absolute coordinates;
the shrinking support estimate is explicitly proved for that norm.

For compactly supported smooth scalar tests, convergence is proved for the
actual convolutions, their actual iterated directional derivatives, and any
finite family of such derivatives simultaneously in all three entries. This
is a planar coordinate result. Rotation covariance, torus periodization,
Sobolev norms, and a Navier--Stokes realization are not asserted.
-/

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable section

namespace FlowAnalysis.LensConcentration

abbrev Plane := ℝ × ℝ

/-- The independent entries of the symmetric stress in the fixed basis. -/
inductive Entry where
  | nn
  | ee
  | ne
  deriving DecidableEq

instance : Fintype Entry where
  elems := {.nn, .ee, .ne}
  complete := by
    intro entry
    cases entry <;> simp

/-- These are exactly the normalized entries already computed from the
two actual translated vortices in `LensKernel`. -/
def kernel (entry : Entry) (R η : ℝ) : Plane → ℝ :=
  match entry with
  | .nn => LensKernel.normalizedNN R η
  | .ee => LensKernel.normalizedEE R η
  | .ne => LensKernel.normalizedNE R η

/-- The three entries of the limiting signed point mass `-e ⊗ e`. -/
def limitMass : Entry → ℝ
  | .nn => 0
  | .ee => -1
  | .ne => 0

/-- A valid shrinking support radius for the actual product maximum norm. -/
def supportRadius (R η : ℝ) : ℝ := Real.sqrt (R * η)

/-- The disk inequalities imply the required maximum-norm bound. This does
not identify a Euclidean disk with a ball for the product maximum norm. -/
theorem norm_le_supportRadius {R η : ℝ} {p : Plane}
    (hp : Lens.InLens R η p.1 p.2) : ‖p‖ ≤ supportRadius R η := by
  have hrad := Lens.radial_bound hp
  have hx : |p.1| ≤ Real.sqrt (R * η) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])
  have hy : |p.2| ≤ Real.sqrt (R * η) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])
  simpa only [Prod.norm_def, Real.norm_eq_abs, supportRadius] using max_le hx hy

/-- Every nonzero actual kernel entry is inside the closed overlap lens. -/
theorem kernel_inside {R η : ℝ} (entry : Entry) {p : Plane}
    (hp : kernel entry R η p ≠ 0) : Lens.InLens R η p.1 p.2 := by
  cases entry with
  | nn =>
    exact LensKernel.normalizedNN_tsupport_subset R η
      (subset_closure (show p ∈ Function.support (LensKernel.normalizedNN R η) from hp))
  | ee =>
    exact LensKernel.normalizedEE_tsupport_subset R η
      (subset_closure (show p ∈ Function.support (LensKernel.normalizedEE R η) from hp))
  | ne =>
    exact LensKernel.normalizedNE_tsupport_subset R η
      (subset_closure (show p ∈ Function.support (LensKernel.normalizedNE R η) from hp))

/-- The concrete pointwise shrinking-support hypothesis. -/
theorem kernel_support (R η : ℝ) (entry : Entry) (p : Plane)
    (hp : kernel entry R η p ≠ 0) : ‖p‖ ≤ supportRadius R η :=
  norm_le_supportRadius (kernel_inside entry hp)

/-- Integrability is inherited from the actual compactly supported densities. -/
theorem kernel_integrable {R : ℝ} (hR : 0 < R) (η : ℝ) (entry : Entry) :
    Integrable (kernel entry R η) := by
  cases entry with
  | nn => exact LensKernel.normalizedNN_integrable hR η
  | ee => exact LensKernel.normalizedEE_integrable hR η
  | ne => exact LensKernel.normalizedNE_integrable hR η

/-- One common integral-of-norm bound holds for all three actual entries.
The `ee` bound is exactly one; the other two are smaller by admissibility. -/
theorem kernel_integral_norm_le_one {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) (entry : Entry) :
    (∫ p : Plane, ‖kernel entry R η p‖) ≤ 1 := by
  have hden : 0 < 3 * R := by positivity
  cases entry with
  | nn =>
    have hb : 4 * η / (3 * R) ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
    simpa only [kernel, Real.norm_eq_abs] using
      (LensKernel.normalizedNN_integral_abs_le hR hη hηR).trans hb
  | ee =>
    simpa only [kernel, Real.norm_eq_abs] using
      (LensKernel.normalizedEE_integral_abs hR hη hηR).le
  | ne =>
    have hb : 2 * η / (3 * R) ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
    simpa only [kernel, Real.norm_eq_abs] using
      (LensKernel.normalizedNE_integral_abs_le hR hη hηR).trans hb

/-- A common error bound for the actual signed total masses. The `ee` mass
error is exactly zero, and the `nn` and `ne` errors follow from total variation. -/
theorem kernel_mass_error_le {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) (entry : Entry) :
    ‖(∫ p : Plane, kernel entry R η p) - limitMass entry‖ ≤
      4 * η / (3 * R) := by
  cases entry with
  | nn =>
    simpa only [kernel, limitMass, sub_zero, Real.norm_eq_abs] using
      LensKernel.normalizedNN_abs_integral_le hR hη hηR
  | ee =>
    change ‖(∫ p : Plane, LensKernel.normalizedEE R η p) - (-1 : ℝ)‖ ≤ _
    rw [LensKernel.normalizedEE_integral hR hη hηR, sub_self, norm_zero]
    positivity
  | ne =>
    change ‖(∫ p : Plane, LensKernel.normalizedNE R η p) - 0‖ ≤ _
    rw [sub_zero, Real.norm_eq_abs]
    calc
      _ ≤ ∫ p : Plane, |LensKernel.normalizedNE R η p| :=
        abs_integral_le_integral_abs
      _ ≤ 2 * η / (3 * R) := LensKernel.normalizedNE_integral_abs_le hR hη hηR
      _ ≤ 4 * η / (3 * R) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Explicit quantitative concentration for the actual vortex-derived
entries, with no abstract kernel assumptions. -/
theorem convolution_error_le {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) (entry : Entry)
    {φ : Plane → ℝ} {L : ℝ≥0} {C : ℝ}
    (hφ : LipschitzWith L φ) (hbound : ∀ x, ‖φ x‖ ≤ C) (x : Plane) :
    ‖Concentration.testConvolution φ (kernel entry R η) volume x -
        φ x • limitMass entry‖ ≤
      (L : ℝ) * supportRadius R η + C * (4 * η / (3 * R)) := by
  have hC : 0 ≤ C := (norm_nonneg (φ 0)).trans (hbound 0)
  have he := Concentration.convolution_error_le_of_l1_bound hφ hbound
    (Real.sqrt_nonneg (R * η)) (kernel_integrable hR η entry)
    (Eventually.of_forall fun p => kernel_support R η entry p)
    (kernel_integral_norm_le_one hR hη hηR entry) (limitMass entry) x
  simp only [mul_one] at he
  exact he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (kernel_mass_error_le hR hη hηR entry) hC) _)

/-- The genuine support radius tends to zero whenever the overlap parameter does. -/
theorem supportRadius_tendsto {ι : Type*} {l : Filter ι}
    {η : ι → ℝ} (R : ℝ) (hηlim : Tendsto η l (𝓝 0)) :
    Tendsto (fun i => supportRadius R (η i)) l (𝓝 0) := by
  simpa only [supportRadius, mul_zero, Real.sqrt_zero] using
    (hηlim.const_mul R).sqrt

/-- The actual signed integrals converge to `0`, `-1`, and `0` respectively. -/
theorem kernel_mass_tendsto {ι : Type*} {l : Filter ι} {η : ι → ℝ} {R : ℝ}
    (hR : 0 < R) (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0)) (entry : Entry) :
    Tendsto (fun i => ∫ p : Plane, kernel entry R (η i) p)
      l (𝓝 (limitMass entry)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun i => norm_nonneg _)
    (fun i => kernel_mass_error_le hR (hadmissible i).1 (hadmissible i).2 entry)
  simpa using (hηlim.const_mul 4).div_const (3 * R)

/-- Uniform concentration of the concrete entries against any bounded
Lipschitz scalar test. -/
theorem tendstoUniformly_convolution {ι : Type*} {l : Filter ι}
    {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0)) (entry : Entry)
    {φ : Plane → ℝ} {L : ℝ≥0} {C : ℝ}
    (hφ : LipschitzWith L φ) (hbound : ∀ x, ‖φ x‖ ≤ C) :
    TendstoUniformly
      (fun i x => Concentration.testConvolution φ (kernel entry R (η i)) volume x)
      (fun x => φ x • limitMass entry) l := by
  exact Concentration.tendstoUniformly_testConvolution hφ hbound
    (fun i => Real.sqrt_nonneg (R * η i))
    (fun i => kernel_integrable hR (η i) entry)
    (fun i => Eventually.of_forall fun p => kernel_support R (η i) entry p)
    (fun i => kernel_integral_norm_le_one hR (hadmissible i).1 (hadmissible i).2 entry)
    (supportRadius_tendsto R hηlim)
    (kernel_mass_tendsto hR hadmissible hηlim entry)

/-- For compactly supported `C¹` tests, the required boundedness and
Lipschitz continuity are consequences, not additional hypotheses. -/
theorem tendstoUniformly_convolution_of_contDiff {ι : Type*} {l : Filter ι}
    {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0)) (entry : Entry)
    {φ : Plane → ℝ} (hcompact : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    TendstoUniformly
      (fun i x => Concentration.testConvolution φ (kernel entry R (η i)) volume x)
      (fun x => φ x • limitMass entry) l := by
  exact Concentration.tendstoUniformly_testConvolution_of_contDiff hcompact hφ
    (fun i => Real.sqrt_nonneg (R * η i))
    (fun i => kernel_integrable hR (η i) entry)
    (fun i => Eventually.of_forall fun p => kernel_support R (η i) entry p)
    (fun i => kernel_integral_norm_le_one hR (hadmissible i).1 (hadmissible i).2 entry)
    (supportRadius_tendsto R hηlim)
    (kernel_mass_tendsto hR hadmissible hηlim entry)

/-- Each actual finite-order directional derivative of each concrete
convolution converges uniformly to the actual derivative of its limit. -/
theorem tendstoUniformly_directionalWord {ι : Type*} {l : Filter ι}
    {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0)) (entry : Entry)
    {φ : Plane → ℝ} (hcompact : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (directions : List Plane) :
    TendstoUniformly
      (fun i x => Concentration.directionalWord directions
        (Concentration.testConvolution φ (kernel entry R (η i)) volume) x)
      (Concentration.directionalWord directions (fun x => φ x • limitMass entry)) l := by
  exact Concentration.tendstoUniformly_directionalWord_testConvolution hcompact hφ
    (fun i => Real.sqrt_nonneg (R * η i))
    (fun i => kernel_integrable hR (η i) entry)
    (fun i => Eventually.of_forall fun p => kernel_support R (η i) entry p)
    (fun i => kernel_integral_norm_le_one hR (hadmissible i).1 (hadmissible i).2 entry)
    (supportRadius_tendsto R hηlim)
    (kernel_mass_tendsto hR hadmissible hηlim entry) directions

/-- Uniform convergence for a finite family of actual directional
derivatives of one concrete entry. -/
theorem tendstoUniformly_finite_directionalWords {ι D : Type*} [Finite D]
    {l : Filter ι} {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0)) (entry : Entry)
    {φ : Plane → ℝ} (hcompact : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (directions : D → List Plane) :
    TendstoUniformly
      (fun i (p : D × Plane) => Concentration.directionalWord (directions p.1)
        (Concentration.testConvolution φ (kernel entry R (η i)) volume) p.2)
      (fun p => Concentration.directionalWord (directions p.1)
        (fun x => φ x • limitMass entry) p.2) l := by
  exact Concentration.tendstoUniformly_finite_directionalWords_testConvolution hcompact hφ
    (fun i => Real.sqrt_nonneg (R * η i))
    (fun i => kernel_integrable hR (η i) entry)
    (fun i => Eventually.of_forall fun p => kernel_support R (η i) entry p)
    (fun i => kernel_integral_norm_le_one hR (hadmissible i).1 (hadmissible i).2 entry)
    (supportRadius_tendsto R hηlim)
    (kernel_mass_tendsto hR hadmissible hηlim entry) directions

/-- The concrete final concentration statement, simultaneous in all three
independent tensor entries, every spatial point, and any finite family of
actual directional derivatives. Only radius/admissibility/limit and test
smoothness/compactness hypotheses remain. -/
theorem tendstoUniformly_all_entries_finite_directionalWords {ι D : Type*} [Finite D]
    {l : Filter ι} {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0))
    {φ : Plane → ℝ} (hcompact : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (directions : D → List Plane) :
    TendstoUniformly
      (fun i (q : Entry × D × Plane) => Concentration.directionalWord (directions q.2.1)
        (Concentration.testConvolution φ (kernel q.1 R (η i)) volume) q.2.2)
      (fun q => Concentration.directionalWord (directions q.2.1)
        (fun x => φ x • limitMass q.1) q.2.2) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hsingle : ∀ entry, ∀ᶠ i in l, ∀ p : D × Plane,
      dist (Concentration.directionalWord (directions p.1)
        (fun x => φ x • limitMass entry) p.2)
        (Concentration.directionalWord (directions p.1)
          (Concentration.testConvolution φ (kernel entry R (η i)) volume) p.2) < ε := by
    intro entry
    exact Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_finite_directionalWords hR hadmissible hηlim entry
        hcompact hφ directions) ε hε
  filter_upwards [Filter.eventually_all.2 hsingle] with i hi q
  exact hi q.1 q.2

end FlowAnalysis.LensConcentration
