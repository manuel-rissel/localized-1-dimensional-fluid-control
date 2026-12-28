module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ScalarConvolution
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Actual convolution derivatives away from a kernel's singular set

A kernel smooth on an open set can be replaced near any compact subset
of that open set by a globally smooth compactly supported function.  The
extension below is constructed with an actual smooth cutoff between two
compact neighborhoods.  It is not supplied as an additional hypothesis.

If the translated support of a test stays in the smooth region, compactness
gives a neighborhood on which convolution with the extension and with the
original kernel agree.  Commutativity of the genuine integral and the
already proved compact-factor differentiation formula then move one or two
derivatives onto the kernel.  All derivative expressions are actual
Frechet derivatives, and the resulting integrands are proved integrable.
-/

noncomputable section

namespace FlowAnalysis.LocalConvolutionDerivatives

open Set Filter MeasureTheory Periodization ScalarConvolution
open scoped Topology Manifold

theorem convolve_eq_swapped (K φ : Plane → ℝ) (x : Plane) :
    convolve K φ x = ∫ y, K (x - y) * φ y := by
  unfold convolve
  rw [← integral_sub_left_eq_self (fun y => K y * φ (x - y)) volume x]
  apply integral_congr_ae
  filter_upwards [] with y
  simp

theorem convolve_comm (K φ : Plane → ℝ) : convolve K φ = convolve φ K := by
  funext x
  rw [convolve_eq_swapped]
  unfold convolve
  apply integral_congr_ae
  filter_upwards [] with y
  exact mul_comm _ _

/-- A compact smooth extension on an actual open neighborhood of a given
compact set.  Two compact thickenings keep the cutoff's closed support
strictly inside the region where the original function is smooth. -/
theorem exists_smooth_compact_extension {K : Plane → ℝ} {D S : Set Plane}
    (hD : IsOpen D) (hK : ContDiffOn ℝ (⊤ : ℕ∞) K D)
    (hS : IsCompact S) (hSD : S ⊆ D) :
    ∃ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      ∃ V : Set Plane, IsOpen V ∧ S ⊆ V ∧ EqOn F K V := by
  obtain ⟨C₁, hC₁, hSC₁, hC₁D⟩ := exists_compact_between hS hD hSD
  obtain ⟨C₂, hC₂, hC₁C₂, hC₂D⟩ := exists_compact_between hC₁ hD hC₁D
  obtain ⟨c, hcs, _, hcsupp, hcOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ, Plane))
      isOpen_interior hC₁.isClosed hC₁C₂
  have hct : tsupport c ⊆ C₂ := by
    rw [tsupport, hcsupp]
    exact closure_minimal interior_subset hC₂.isClosed
  have hcc : HasCompactSupport c :=
    hC₂.of_isClosed_subset (isClosed_tsupport c) hct
  have hcs' : ContDiff ℝ (⊤ : ℕ∞) c := hcs.contDiff
  let F : Plane → ℝ := fun p => c p * K p
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ tsupport c
    · have hpD := hC₂D (hct hp)
      exact hcs'.contDiffAt.mul ((hK p hpD).contDiffAt (hD.mem_nhds hpD))
    · have hz : F =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport c).isOpen_compl.mem_nhds hp] with q hq
        dsimp [F]
        rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  refine ⟨F, hF, hcc.mul_right, interior C₁, isOpen_interior, hSC₁, ?_⟩
  intro p hp
  dsimp [F]
  rw [(hcOne p).mp (interior_subset hp), one_mul]

/-- The compact support of the test gives a uniform neighborhood of the
convolution point where every contributing kernel argument stays in V. -/
theorem convolve_eventuallyEq_of_eqOn {F K φ : Plane → ℝ} {V : Set Plane}
    (hc : HasCompactSupport φ) (hV : IsOpen V) (hFK : EqOn F K V)
    (x : Plane) (hx : ∀ y ∈ tsupport φ, x - y ∈ V) :
    convolve F φ =ᶠ[𝓝 x] convolve K φ := by
  have ht : ∀ᶠ z in 𝓝 x, ∀ y ∈ tsupport φ, z - y ∈ V := by
    apply hc.isCompact.eventually_forall_of_forall_eventually
    intro y hy
    exact (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds
      (hV.mem_nhds (hx y hy))
  filter_upwards [ht] with z hz
  rw [convolve_eq_swapped, convolve_eq_swapped]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : φ y = 0
  · simp [hy]
  · rw [hFK (hz y (subset_tsupport φ hy))]

theorem eqOn_eventuallyEq {F K : Plane → ℝ} {V : Set Plane}
    (hV : IsOpen V) (hFK : EqOn F K V) {p : Plane} (hp : p ∈ V) :
    F =ᶠ[𝓝 p] K := by
  filter_upwards [hV.mem_nhds hp] with q hq
  exact hFK hq

theorem second_directional_eq_of_eventuallyEq {F K : Plane → ℝ} {p : Plane}
    (h : F =ᶠ[𝓝 p] K) (d e : Plane) :
    fderiv ℝ (fun q => fderiv ℝ F q d) p e =
      fderiv ℝ (fun q => fderiv ℝ K q d) p e := by
  have hd : (fun q => fderiv ℝ F q d) =ᶠ[𝓝 p] (fun q => fderiv ℝ K q d) :=
    h.fderiv.mono (fun q hq => congrArg (fun A : Plane →L[ℝ] ℝ => A d) hq)
  exact congrArg (fun A : Plane →L[ℝ] ℝ => A e) hd.fderiv_eq

/-- Differentiation on a compact smooth left kernel follows by swapping
the genuine convolution integral and applying compact-right differentiation. -/
theorem fderiv_convolve_smooth_left {F φ : Plane → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (hφ : Continuous φ) (x d : Plane) :
    fderiv ℝ (convolve F φ) x d = ∫ y, fderiv ℝ F (x - y) d * φ y := by
  rw [convolve_comm, fderiv_convolve hφ.locallyIntegrable hF hFc]
  unfold convolve
  apply integral_congr_ae
  filter_upwards [] with y
  exact mul_comm _ _

theorem second_directional_convolve_smooth_left {F φ : Plane → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (hφ : Continuous φ) (x d e : Plane) :
    fderiv ℝ (fun p => fderiv ℝ (convolve F φ) p d) x e =
      ∫ y, fderiv ℝ (fun q => fderiv ℝ F q d) (x - y) e * φ y := by
  rw [convolve_comm, second_directional_convolve hφ.locallyIntegrable hF hFc]
  unfold convolve
  apply integral_congr_ae
  filter_upwards [] with y
  exact mul_comm _ _

/-- A single manufactured smooth kernel has both the required convolution
germ and the required kernel germs at every point of the translated test
support.  Nothing is asserted about the original kernel outside D. -/
theorem exists_smooth_kernel_replacement {K φ : Plane → ℝ} {D : Set Plane}
    (hD : IsOpen D) (hKs : ContDiffOn ℝ (⊤ : ℕ∞) K D)
    (hc : HasCompactSupport φ) (x : Plane)
    (hx : ∀ y ∈ tsupport φ, x - y ∈ D) :
    ∃ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      (convolve F φ =ᶠ[𝓝 x] convolve K φ) ∧
      ∀ y ∈ tsupport φ, F =ᶠ[𝓝 (x - y)] K := by
  let S : Set Plane := (fun y => x - y) '' tsupport φ
  have hS : IsCompact S := hc.isCompact.image (continuous_const.sub continuous_id)
  have hSD : S ⊆ D := by
    rintro p ⟨y, hy, rfl⟩
    exact hx y hy
  obtain ⟨F, hF, hFc, V, hV, hSV, hFK⟩ :=
    exists_smooth_compact_extension hD hKs hS hSD
  have hXV : ∀ y ∈ tsupport φ, x - y ∈ V :=
    fun y hy => hSV ⟨y, hy, rfl⟩
  exact ⟨F, hF, hFc, convolve_eventuallyEq_of_eqOn hc hV hFK x hXV,
    fun y hy => eqOn_eventuallyEq hV hFK (hXV y hy)⟩

theorem first_integrand_eq_of_kernel_germs {F K φ : Plane → ℝ} {x : Plane}
    (h : ∀ y ∈ tsupport φ, F =ᶠ[𝓝 (x - y)] K) (d : Plane) :
    (fun y => fderiv ℝ F (x - y) d * φ y) =
      fun y => fderiv ℝ K (x - y) d * φ y := by
  funext y
  by_cases hy : φ y = 0
  · simp [hy]
  · rw [(h y (subset_tsupport φ hy)).fderiv_eq]

theorem second_integrand_eq_of_kernel_germs {F K φ : Plane → ℝ} {x : Plane}
    (h : ∀ y ∈ tsupport φ, F =ᶠ[𝓝 (x - y)] K) (d e : Plane) :
    (fun y => fderiv ℝ (fun q => fderiv ℝ F q d) (x - y) e * φ y) =
      fun y => fderiv ℝ (fun q => fderiv ℝ K q d) (x - y) e * φ y := by
  funext y
  by_cases hy : φ y = 0
  · simp [hy]
  · rw [second_directional_eq_of_eventuallyEq (h y (subset_tsupport φ hy)) d e]

/-- The first kernel-derivative integral is genuinely integrable.  Only
the kernel's smoothness near the translated test support is used. -/
theorem integrable_first_kernel_derivative {K φ : Plane → ℝ} {D : Set Plane}
    (hD : IsOpen D) (hKs : ContDiffOn ℝ (⊤ : ℕ∞) K D)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (x : Plane)
    (hx : ∀ y ∈ tsupport φ, x - y ∈ D) (d : Plane) :
    Integrable (fun y => fderiv ℝ K (x - y) d * φ y) := by
  obtain ⟨F, hF, _, _, hg⟩ := exists_smooth_kernel_replacement hD hKs hc x hx
  rw [← first_integrand_eq_of_kernel_germs hg d]
  exact (((directional_contDiff hF d).continuous.comp
    (continuous_const.sub continuous_id)).mul hφ).integrable_of_hasCompactSupport hc.mul_left

/-- The second kernel-derivative integral is genuinely integrable. -/
theorem integrable_second_kernel_derivative {K φ : Plane → ℝ} {D : Set Plane}
    (hD : IsOpen D) (hKs : ContDiffOn ℝ (⊤ : ℕ∞) K D)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (x : Plane)
    (hx : ∀ y ∈ tsupport φ, x - y ∈ D) (d e : Plane) :
    Integrable (fun y =>
      fderiv ℝ (fun q => fderiv ℝ K q d) (x - y) e * φ y) := by
  obtain ⟨F, hF, _, _, hg⟩ := exists_smooth_kernel_replacement hD hKs hc x hx
  rw [← second_integrand_eq_of_kernel_germs hg d e]
  exact (((directional_contDiff (directional_contDiff hF d) e).continuous.comp
    (continuous_const.sub continuous_id)).mul hφ).integrable_of_hasCompactSupport hc.mul_left

/-- The first derivative of an actual convolution may be placed on a
kernel that is smooth near the translated support.  Actual differentiability
of the convolution follows from local integrability and the compact smooth
test, rather than being assumed as an interchange formula. -/
theorem fderiv_convolve_of_contDiffOn {K φ : Plane → ℝ} {D : Set Plane}
    (hK : LocallyIntegrable K) (hD : IsOpen D)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) K D)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (x : Plane)
    (hx : ∀ y ∈ tsupport φ, x - y ∈ D) (d : Plane) :
    fderiv ℝ (convolve K φ) x d = ∫ y, fderiv ℝ K (x - y) d * φ y := by
  obtain ⟨F, hF, hFc, hconv, hg⟩ := exists_smooth_kernel_replacement hD hKs hc x hx
  have hKd := ((convolve_contDiff hK hφ hc).differentiable (by simp) x).hasFDerivAt
  have hFsm := convolve_contDiff hF.continuous.locallyIntegrable hφ hc
  have hFd := (hFsm.differentiable (by simp) x).hasFDerivAt
  have hd : fderiv ℝ (convolve K φ) x = fderiv ℝ (convolve F φ) x :=
    hKd.unique (hFd.congr_of_eventuallyEq hconv.symm)
  rw [hd, fderiv_convolve_smooth_left hF hFc hφ.continuous,
    first_integrand_eq_of_kernel_germs hg d]

/-- The actual second derivative is the integral of the actual second
kernel derivative.  The smooth extension and every needed neighborhood
are manufactured from compact support and the displayed open-set hypothesis. -/
theorem second_directional_convolve_of_contDiffOn {K φ : Plane → ℝ} {D : Set Plane}
    (hK : LocallyIntegrable K) (hD : IsOpen D)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) K D)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (x : Plane)
    (hx : ∀ y ∈ tsupport φ, x - y ∈ D) (d e : Plane) :
    fderiv ℝ (fun p => fderiv ℝ (convolve K φ) p d) x e =
      ∫ y, fderiv ℝ (fun q => fderiv ℝ K q d) (x - y) e * φ y := by
  obtain ⟨F, hF, hFc, hconv, hg⟩ := exists_smooth_kernel_replacement hD hKs hc x hx
  have hdconv : (fun p => fderiv ℝ (convolve F φ) p d) =ᶠ[𝓝 x]
      (fun p => fderiv ℝ (convolve K φ) p d) :=
    hconv.fderiv.mono (fun p hp => congrArg (fun A : Plane →L[ℝ] ℝ => A d) hp)
  have hKsm := directional_contDiff (convolve_contDiff hK hφ hc) d
  have hFsm := directional_contDiff
    (convolve_contDiff hF.continuous.locallyIntegrable hφ hc) d
  have hKd := (hKsm.differentiable (by simp) x).hasFDerivAt
  have hFd := (hFsm.differentiable (by simp) x).hasFDerivAt
  have hd : fderiv ℝ (fun p => fderiv ℝ (convolve K φ) p d) x =
      fderiv ℝ (fun p => fderiv ℝ (convolve F φ) p d) x :=
    hKd.unique (hFd.congr_of_eventuallyEq hdconv.symm)
  rw [hd, second_directional_convolve_smooth_left hF hFc hφ.continuous,
    second_integrand_eq_of_kernel_germs hg d e]

end FlowAnalysis.LocalConvolutionDerivatives
