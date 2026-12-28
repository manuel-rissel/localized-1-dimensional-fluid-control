module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LensRotation
public import FlowAnalysis.PeriodicConvolution
public import FlowAnalysis.PeriodicSobolev

@[expose] public section

/-!
# Actual periodic lens concentration and derivative Sobolev estimates

These are periodic representatives on `ℝ × ℝ`, with arbitrary positive
period `L`. The periodic fields are actual lattice sums of the actual
vortex-derived kernels and their planar convolutions. Their smoothness,
periodicity, derivative identities and finite-order L² convergence are
proved. No identification with a quotient manifold or Fourier Sobolev
space is built into the statement.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace FlowAnalysis.TorusConcentration

open FlowAnalysis.Periodization FlowAnalysis.Concentration
open FlowAnalysis.PeriodicConvolution FlowAnalysis.PeriodicSobolev

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

theorem kernel_contDiff (a : Circle) (entry : Entry) (R η : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (LensRotation.kernel a entry R η) := by
  have hm : ContDiff ℝ (⊤ : ℕ∞) (LensRotation.vortexMinus a R η) :=
    (Cutoff.smallW_contDiff R).comp (contDiff_id.add contDiff_const)
  have hp : ContDiff ℝ (⊤ : ℕ∞) (LensRotation.vortexPlus a R η) :=
    (Cutoff.smallW_contDiff R).comp (contDiff_id.sub contDiff_const)
  have heq : LensRotation.kernel a entry R η = fun p =>
      LensRotation.mixedEntry entry (LensRotation.vortexMinus a R η p)
        (LensRotation.vortexPlus a R η p) / LensKernel.mass R η :=
    funext (LensRotation.kernel_from_vortices a entry R η)
  rw [heq]
  cases entry with
  | nn => exact ((hm.fst.mul hp.fst).add (hp.fst.mul hm.fst)).div_const _
  | ee => exact ((hm.snd.mul hp.snd).add (hp.snd.mul hm.snd)).div_const _
  | ne => exact ((hm.fst.mul hp.snd).add (hp.fst.mul hm.snd)).div_const _

theorem kernel_hasCompactSupport (a : Circle) (entry : Entry) (R η : ℝ) :
    HasCompactSupport (LensRotation.kernel a entry R η) :=
  hasCompactSupport_of_support_bound (LensRotation.kernel_support a entry R η)

/-- A common support bound for all admissible lens thicknesses. -/
theorem kernel_support_uniform (a : Circle) {R η : ℝ} (hR : 0 < R)
    (hηR : η < R / 4) (entry : Entry) (p : Plane)
    (hp : LensRotation.kernel a entry R η p ≠ 0) :
    ‖p‖ ≤ ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖ * R := by
  have hs : Real.sqrt (R * η) ≤ R := Real.sqrt_le_iff.mpr ⟨hR.le, by nlinarith⟩
  exact (LensRotation.kernel_support a entry R η p hp).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

def periodicKernel (a : Circle) (L : ℝ) (entry : Entry) (R η : ℝ) : Plane → ℝ :=
  periodize L (LensRotation.kernel a entry R η)

theorem periodicKernel_contDiff (a : Circle) {L : ℝ} (hL : 0 < L)
    (entry : Entry) (R η : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicKernel a L entry R η) :=
  contDiff_periodize hL (kernel_hasCompactSupport a entry R η) (kernel_contDiff a entry R η)

theorem periodicKernel_shift (a : Circle) (L : ℝ) (entry : Entry) (R η : ℝ)
    (p : Plane) (n : Lattice) :
    periodicKernel a L entry R η (p + shift L n) = periodicKernel a L entry R η p :=
  periodize_shift L _ p n

/-- With an explicit margin, the periodic stress agrees with the actual
normalized physical-vortex stress in the chosen planar chart. -/
theorem periodicKernel_eq_physical_stress (a : Circle) {L : ℝ} (hL : 0 < L)
    (entry : Entry) (R η : ℝ) (p : Plane)
    (hmargin : ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖ *
      LensConcentration.supportRadius R η + ‖p‖ < L) :
    periodicKernel a L entry R η p =
      LensRotation.mixedEntry entry (LensRotation.vortexMinus a R η p)
        (LensRotation.vortexPlus a R η p) / LensKernel.mass R η := by
  rw [periodicKernel, periodize_eq_of_support_margin hL
    (LensRotation.kernel_support a entry R η) p hmargin]
  exact LensRotation.kernel_from_vortices a entry R η p

def periodicLensConvolution (a : Circle) (L : ℝ) (entry : Entry) (R η : ℝ)
    (φ : Plane → ℝ) : Plane → ℝ :=
  periodize L (testConvolution φ (LensRotation.kernel a entry R η) volume)

def periodicLensLimit (a : Circle) (L : ℝ) (entry : Entry) (φ : Plane → ℝ) : Plane → ℝ :=
  fun p => periodize L φ p * LensRotation.limitMass a entry

theorem periodicLensConvolution_eq_integral (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (entry : Entry) (η : ℝ)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    periodicLensConvolution a L entry R η φ =
      testConvolution (periodize L φ) (LensRotation.kernel a entry R η) volume :=
  periodize_testConvolution hL hc hφ (LensRotation.kernel_integrable a hR η entry)
    (kernel_hasCompactSupport a entry R η)

theorem periodicLensConvolution_contDiff (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (entry : Entry) (η : ℝ)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicLensConvolution a L entry R η φ) :=
  contDiff_periodize hL
    (hasCompactSupport_testConvolution hc (kernel_hasCompactSupport a entry R η))
    (contDiff_testConvolution hc hφ (LensRotation.kernel_integrable a hR η entry))

theorem periodicLensLimit_contDiff (a : Circle) {L : ℝ} (hL : 0 < L)
    (entry : Entry) {φ : Plane → ℝ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicLensLimit a L entry φ) :=
  (contDiff_periodize hL hc hφ).mul contDiff_const

theorem periodicLensConvolution_shift (a : Circle) (L : ℝ) (entry : Entry) (R η : ℝ)
    (φ : Plane → ℝ) (p : Plane) (n : Lattice) :
    periodicLensConvolution a L entry R η φ (p + shift L n) =
      periodicLensConvolution a L entry R η φ p := periodize_shift L _ p n

/-- Every actual directional derivative of the periodic convolution
converges uniformly throughout the entire plane. -/
theorem tendstoUniformly_directionalWord (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    (entry : Entry) {φ : Plane → ℝ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (vs : List Plane) :
    TendstoUniformly
      (fun i => directionalWord vs (periodicLensConvolution a L entry R (η i) φ))
      (directionalWord vs (periodicLensLimit a L entry φ)) l := by
  obtain ⟨B, hB⟩ := exists_support_bound hc
  let C := ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖ * R
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hR.le
  have hFbound : ∀ i p, testConvolution φ (LensRotation.kernel a entry R (η i)) volume p ≠ 0 →
      ‖p‖ ≤ B + C := fun i => support_bound_testConvolution hB
        (kernel_support_uniform a hR (hadmissible i).2 entry)
  have hfbound : ∀ p, φ p * LensRotation.limitMass a entry ≠ 0 → ‖p‖ ≤ B + C := by
    intro p hp
    exact (hB p (mul_ne_zero_iff.mp hp).1).trans (le_add_of_nonneg_right hC)
  have hlim := LensRotation.tendstoUniformly_directionalWord a hR hadmissible hηlim entry hc hφ vs
  have hperiod := tendstoUniformly_periodize hL
    (fun i => support_bound_directionalWord (hFbound i) vs)
    (support_bound_directionalWord hfbound vs) hlim
  have hleft : (fun i => directionalWord vs (periodicLensConvolution a L entry R (η i) φ)) =
      (fun i => periodize L (directionalWord vs
        (testConvolution φ (LensRotation.kernel a entry R (η i)) volume))) := by
    funext i
    exact directionalWord_periodize hL
      (hasCompactSupport_testConvolution hc (kernel_hasCompactSupport a entry R (η i)))
      (contDiff_testConvolution hc hφ (LensRotation.kernel_integrable a hR (η i) entry)) vs
  have hright : directionalWord vs (periodicLensLimit a L entry φ) =
      periodize L (directionalWord vs (fun p => φ p * LensRotation.limitMass a entry)) := by
    change directionalWord vs (fun p => periodize L φ p * LensRotation.limitMass a entry) = _
    rw [← periodize_mul_const]
    exact directionalWord_periodize hL hc.mul_right (hφ.mul contDiff_const) vs
  rw [hleft, hright]
  exact hperiod

/-- The actual finite integer-order derivative energy tends to zero for
every desired Sobolev order. All integrals are over the physical period cell. -/
theorem tendsto_sobolevDerivativeEnergy (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    (entry : Entry) {φ : Plane → ℝ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (m : ℕ) :
    Tendsto (fun i => sobolevDerivativeEnergy m L
      (periodicLensConvolution a L entry R (η i) φ) (periodicLensLimit a L entry φ)) l (𝓝 0) :=
  PeriodicSobolev.tendsto_sobolevDerivativeEnergy hL
    (fun i => periodicLensConvolution_contDiff a hL hR entry (η i) hc hφ)
    (periodicLensLimit_contDiff a hL entry hc hφ)
    (fun vs => tendstoUniformly_directionalWord a hL hR hadmissible hηlim entry hc hφ vs) m

theorem tendsto_sobolevDerivativeNorm (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    (entry : Entry) {φ : Plane → ℝ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (m : ℕ) :
    Tendsto (fun i => Real.sqrt (sobolevDerivativeEnergy m L
      (periodicLensConvolution a L entry R (η i) φ) (periodicLensLimit a L entry φ))) l (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
    (tendsto_sobolevDerivativeEnergy a hL hR hadmissible hηlim entry hc hφ m)

theorem tendsto_tensor_sobolevDerivativeEnergy (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (m : ℕ) :
    Tendsto (fun i => ∑ entry : Entry, sobolevDerivativeEnergy m L
      (periodicLensConvolution a L entry R (η i) φ) (periodicLensLimit a L entry φ)) l (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun entry _ => tendsto_sobolevDerivativeEnergy a hL hR hadmissible hηlim entry hc hφ m)

theorem periodicLensLimit_eq_negativeRankOne (a : Circle) (L : ℝ)
    (entry : Entry) (φ : Plane → ℝ) :
    periodicLensLimit a L entry φ = fun p =>
      periodize L φ p * LensRotation.negativeRankOne (LensRotation.tangent a) entry := by
  funext p
  change periodize L φ p * LensRotation.limitMass a entry = _
  rw [LensRotation.limitMass_eq_negativeRankOne]

/-- Every Euclidean unit direction is realized by an actual rotated
periodic lens sequence with the required negative rank-one limit. -/
theorem tendsto_prescribed_unit_direction_sobolevEnergy
    (e : Plane) (he : e.1 ^ 2 + e.2 ^ 2 = 1) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    (entry : Entry) {φ : Plane → ℝ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (m : ℕ) :
    Tendsto (fun i => sobolevDerivativeEnergy m L
      (periodicLensConvolution (LensRotation.rotationWithTangent e he) L entry R (η i) φ)
      (fun p => periodize L φ p * LensRotation.negativeRankOne e entry)) l (𝓝 0) := by
  simpa only [periodicLensLimit_eq_negativeRankOne, LensRotation.rotationWithTangent_tangent] using
    tendsto_sobolevDerivativeEnergy (LensRotation.rotationWithTangent e he)
      hL hR hadmissible hηlim entry hc hφ m

end
end FlowAnalysis.TorusConcentration
