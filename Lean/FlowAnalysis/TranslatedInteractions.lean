module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.VortexTransport
public import FlowAnalysis.SobolevLens
public import FlowAnalysis.SobolevTranslation

@[expose] public section

/-!
# Actual translated periodic vortices and mixed interactions

The parameter `z` translates a physical field by `u(p-z)`. The two lens
vortices are exactly the periodized seed vortices centered at `z-c` and
`z+c`, with the genuine rotated displacement `c`. Their actual mixed
transport is identified with the translated divergence of the normalized
periodic lens kernel. The no-cross-image condition is kept explicit.
These are physical identities and Sobolev realizations; no dynamic
availability of the translated fields is assumed or concluded.
-/

noncomputable section

namespace FlowAnalysis.TranslatedInteractions

open Set PhysicalStress Periodization PeriodicVortices VortexTransport
open TorusSmooth SmoothSobolev SobolevLens TorusFourier

abbrev Plane := ℝ × ℝ

def translate {E : Type*} (z : Plane) (f : Plane → E) : Plane → E := fun p => f (p - z)

theorem translate_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Plane) {f : Plane → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (translate z f) :=
  hf.comp (contDiff_id.sub contDiff_const)

theorem fderiv_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z p : Plane) (f : Plane → E) :
    fderiv ℝ (translate z f) p = fderiv ℝ f (p - z) := by
  change fderiv ℝ (fun q => f (q - z)) p = fderiv ℝ f (p - z)
  simpa only [sub_eq_add_neg] using
    fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := p) (-z)

theorem translate_periodic {E : Type*} (z : Plane) {f : Plane → E} {L : ℝ}
    (hf : ∀ p n, f (p + shift L n) = f p) (p : Plane) (n : Lattice) :
    translate z f (p + shift L n) = translate z f p := by
  change f (p + shift L n - z) = f (p - z)
  rw [show p + shift L n - z = (p - z) + shift L n by abel]
  exact hf _ _

theorem periodize_translate (z : Plane) (L : ℝ) (f : Plane → ℝ) :
    periodize L (translate z f) = translate z (periodize L f) := by
  funext p
  unfold periodize translate
  apply finsum_congr
  intro n
  congr 1
  abel

theorem periodizeVector_translate (z : Plane) (L : ℝ) (u : Plane → Plane) :
    periodizeVector L (translate z u) = translate z (periodizeVector L u) := by
  funext p
  exact Prod.ext (congrFun (periodize_translate z L (fun q => (u q).1)) p)
    (congrFun (periodize_translate z L (fun q => (u q).2)) p)

theorem transport_translate (z : Plane) (u v : Plane → Plane) (p : Plane) :
    transport (translate z u) (translate z v) p = translate z (transport u v) p := by
  change fderiv ℝ (translate z v) p (u (p - z)) = fderiv ℝ v (p - z) (u (p - z))
  rw [fderiv_translate]

theorem stressDivergence_translate (z : Plane) (S : PhysicalStress.Entry → Plane → ℝ)
    (p : Plane) :
    stressDivergence (fun e => translate z (S e)) p = translate z (stressDivergence S) p := by
  change (fderiv ℝ (translate z (S .nn)) p (1, 0) +
      fderiv ℝ (translate z (S .ne)) p (0, 1),
    fderiv ℝ (translate z (S .ne)) p (1, 0) +
      fderiv ℝ (translate z (S .ee)) p (0, 1)) = _
  simp only [fderiv_translate]
  rfl

def lensDisplacement (a : Circle) (R η : ℝ) : Plane :=
  LensRotation.rotation a ((2 * R - η) / 2, 0)

/-- The actual seed translated to a prescribed center and then periodized. -/
def centeredVortex (L R : ℝ) (c : Plane) : Plane → Plane :=
  periodizeVector L (translate c (Cutoff.smallW R))

theorem centeredVortex_eq_translate (L R : ℝ) (c : Plane) :
    centeredVortex L R c = translate c (periodizeVector L (Cutoff.smallW R)) :=
  periodizeVector_translate c L (Cutoff.smallW R)

theorem centeredVortex_contDiff {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (c : Plane) : ContDiff ℝ (⊤ : ℕ∞) (centeredVortex L R c) := by
  rw [centeredVortex_eq_translate]
  exact translate_contDiff c
    (periodizeVector_contDiff hL (Cutoff.smallW_contDiff R) (smallW_support_norm hR))

theorem centeredVortex_shift (L R : ℝ) (c p : Plane) (n : Lattice) :
    centeredVortex L R c (p + shift L n) = centeredVortex L R c p :=
  periodizeVector_shift L (translate c (Cutoff.smallW R)) p n

theorem centeredVortex_divergence {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (c p : Plane) : divergence (centeredVortex L R c) p = 0 := by
  rw [centeredVortex_eq_translate]
  change divergence (fun q => periodizeVector L (Cutoff.smallW R) (q - c)) p = 0
  simp only [sub_eq_add_neg]
  rw [VortexTransport.divergence_translate]
  exact divergence_periodizeVector_zero hL (Cutoff.smallW_contDiff R)
    (smallW_support_norm hR) (smallW_divergence R) _

/-- The actual mixed physical transport of two seed vortices at specified
centers, including their full periodizations. -/
def centeredMixedTransport (L R : ℝ) (c₁ c₂ : Plane) (p : Plane) : Plane :=
  transport (centeredVortex L R c₁) (centeredVortex L R c₂) p +
    transport (centeredVortex L R c₂) (centeredVortex L R c₁) p

theorem centeredMixedTransport_eq_stressDivergence {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (c₁ c₂ : Plane) :
    centeredMixedTransport L R c₁ c₂ =
      stressDivergence (mixedStress (centeredVortex L R c₁) (centeredVortex L R c₂)) := by
  funext p
  exact (mixedStress_divergence_of_solenoidal
    ((centeredVortex_contDiff hL hR c₁).differentiable (by simp) p)
    ((centeredVortex_contDiff hL hR c₂).differentiable (by simp) p)
    (centeredVortex_divergence hL hR c₁ p) (centeredVortex_divergence hL hR c₂ p)).symm

theorem centeredMixedTransport_contDiff {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (c₁ c₂ : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (centeredMixedTransport L R c₁ c₂) := by
  rw [centeredMixedTransport_eq_stressDivergence hL hR]
  exact stressDivergence_contDiff (mixedStress_contDiff
    (centeredVortex_contDiff hL hR c₁) (centeredVortex_contDiff hL hR c₂))

theorem centeredMixedTransport_periodic {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (c₁ c₂ p : Plane) (n : Lattice) :
    centeredMixedTransport L R c₁ c₂ (p + shift L n) =
      centeredMixedTransport L R c₁ c₂ p := by
  rw [centeredMixedTransport_eq_stressDivergence hL hR]
  apply stressDivergence_shift
  intro e q m
  change LensRotation.mixedEntry e (centeredVortex L R c₁ (q + shift L m))
    (centeredVortex L R c₂ (q + shift L m)) = _
  rw [centeredVortex_shift, centeredVortex_shift]
  rfl

theorem translated_vortexMinus_eq_centered (a : Circle) (L R η : ℝ) (z : Plane) :
    translate z (periodicVortexMinus a L R η) =
      centeredVortex L R (z - lensDisplacement a R η) := by
  change translate z (periodizeVector L (LensRotation.vortexMinus a R η)) = _
  rw [centeredVortex, ← periodizeVector_translate]
  congr 1
  funext p
  change Cutoff.smallW R ((p - z) + lensDisplacement a R η) =
    Cutoff.smallW R (p - (z - lensDisplacement a R η))
  congr 1
  abel

theorem translated_vortexPlus_eq_centered (a : Circle) (L R η : ℝ) (z : Plane) :
    translate z (periodicVortexPlus a L R η) =
      centeredVortex L R (z + lensDisplacement a R η) := by
  change translate z (periodizeVector L (LensRotation.vortexPlus a R η)) = _
  rw [centeredVortex, ← periodizeVector_translate]
  congr 1
  funext p
  change Cutoff.smallW R ((p - z) - lensDisplacement a R η) =
    Cutoff.smallW R (p - (z + lensDisplacement a R η))
  congr 1
  abel

/-- The concrete unprojected mixed physical transport. -/
def mixedTransport (a : Circle) (L R η : ℝ) (p : Plane) : Plane :=
  transport (periodicVortexMinus a L R η) (periodicVortexPlus a L R η) p +
    transport (periodicVortexPlus a L R η) (periodicVortexMinus a L R η) p

theorem mixedTransport_eq_stressDivergence (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (η : ℝ) :
    mixedTransport a L R η = stressDivergence
      (mixedStress (periodicVortexMinus a L R η) (periodicVortexPlus a L R η)) := by
  funext p
  exact (mixedStress_periodicVortices a hL hR η p).symm

theorem mixedTransport_contDiff (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (η : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (mixedTransport a L R η) := by
  rw [mixedTransport_eq_stressDivergence a hL hR]
  exact stressDivergence_contDiff (mixedStress_contDiff
    (periodicVortexMinus_contDiff a hL hR η) (periodicVortexPlus_contDiff a hL hR η))

theorem mixedTransport_periodic (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (η : ℝ) (p : Plane) (n : Lattice) :
    mixedTransport a L R η (p + shift L n) = mixedTransport a L R η p := by
  rw [mixedTransport_eq_stressDivergence a hL hR]
  apply stressDivergence_shift
  intro e q m
  change LensRotation.mixedEntry e
      (periodizeVector L (LensRotation.vortexMinus a R η) (q + shift L m))
      (periodizeVector L (LensRotation.vortexPlus a R η) (q + shift L m)) = _
  rw [periodizeVector_shift, periodizeVector_shift]
  rfl

/-- The translated physical interaction has exactly the prescribed centers. -/
theorem translated_mixedTransport_eq_centered (a : Circle) (L R η : ℝ) (z p : Plane) :
    translate z (mixedTransport a L R η) p =
      transport (centeredVortex L R (z - lensDisplacement a R η))
        (centeredVortex L R (z + lensDisplacement a R η)) p +
      transport (centeredVortex L R (z + lensDisplacement a R η))
        (centeredVortex L R (z - lensDisplacement a R η)) p := by
  rw [← translated_vortexMinus_eq_centered, ← translated_vortexPlus_eq_centered,
    transport_translate, transport_translate]
  rfl

def kernelDivergence (a : Circle) (L R η : ℝ) : Plane → Plane :=
  stressDivergence (fun e => TorusConcentration.periodicKernel a L e R η)

theorem kernelDivergence_contDiff (a : Circle) {L : ℝ} (hL : 0 < L) (R η : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kernelDivergence a L R η) :=
  stressDivergence_contDiff (fun e => TorusConcentration.periodicKernel_contDiff a hL e R η)

theorem kernelDivergence_periodic (a : Circle) (L R η : ℝ) (p : Plane) (n : Lattice) :
    kernelDivergence a L R η (p + shift L n) = kernelDivergence a L R η p :=
  stressDivergence_shift (fun e => TorusConcentration.periodicKernel_shift a L e R η) p n

theorem kernelDivergence_eq_normalized_transport (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (η : ℝ) (hsmall : 2 * packetRadius a R η < L) :
    kernelDivergence a L R η = fun p =>
      (LensKernel.mass R η)⁻¹ • mixedTransport a L R η p := by
  funext p
  exact periodicKernel_stressDivergence_eq_transport a hL hR η hsmall p

/-- The exact shifted kernel-to-interaction identity retains its packet
margin and the genuine physical center geometry. -/
theorem translated_kernelDivergence_eq_centered_transport (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (η : ℝ) (hsmall : 2 * packetRadius a R η < L)
    (z p : Plane) :
    translate z (kernelDivergence a L R η) p = (LensKernel.mass R η)⁻¹ •
      (transport (centeredVortex L R (z - lensDisplacement a R η))
        (centeredVortex L R (z + lensDisplacement a R η)) p +
       transport (centeredVortex L R (z + lensDisplacement a R η))
        (centeredVortex L R (z - lensDisplacement a R η)) p) := by
  rw [kernelDivergence_eq_normalized_transport a hL hR η hsmall]
  exact congrArg (fun v : Plane => (LensKernel.mass R η)⁻¹ • v)
    (translated_mixedTransport_eq_centered a L R η z p)

/-- Actual compact translated seed support, before periodization. -/
theorem translated_seed_support {R : ℝ} (hR : 0 < R) (c p : Plane)
    (hp : translate c (Cutoff.smallW R) p ≠ 0) : ‖p - c‖ ≤ R :=
  smallW_support_norm hR (p - c) hp

/-- The topological support of the planar seed is in its closed radius
ball. This statement is deliberately before periodization. -/
theorem translated_seed_tsupport_subset_closedBall {R : ℝ} (hR : 0 < R) (c : Plane) :
    tsupport (translate c (Cutoff.smallW R)) ⊆ Metric.closedBall c R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  simpa only [Metric.mem_closedBall, dist_eq_norm] using translated_seed_support hR c p hp

theorem translated_seed_tsupport_subset_region {R : ℝ} {Ω : Set Plane}
    (hR : 0 < R) (c : Plane) (hc : Metric.closedBall c R ⊆ Ω) :
    tsupport (translate c (Cutoff.smallW R)) ⊆ Ω :=
  (translated_seed_tsupport_subset_closedBall hR c).trans hc

theorem translated_seed_tsupport_subset_ball {R r : ℝ} (hR : 0 < R)
    (c : Plane) (hc : ‖c‖ + R < r) :
    tsupport (translate c (Cutoff.smallW R)) ⊆ Metric.ball (0 : Plane) r := by
  apply translated_seed_tsupport_subset_region hR c
  intro p hp
  have hp' : ‖p - c‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hp
  have hn : ‖p‖ ≤ ‖p - c‖ + ‖c‖ := by simpa using norm_add_le (p - c) c
  have hpr : ‖p‖ < r := by linarith
  simpa only [Metric.mem_ball, dist_zero_right] using hpr

theorem lensDisplacement_norm_le (a : Circle) {R η : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hηR : η < R / 4) :
    ‖lensDisplacement a R η‖ ≤ ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖ * R := by
  have h := packetRadius_le_uniform a hR hη hηR
  change R + ‖lensDisplacement a R η‖ ≤ _ at h
  nlinarith

/-- A single strict geometric margin places both actual centers inside
the designated planar ball. -/
theorem centers_mem_ball (a : Circle) (R η : ℝ) {r : ℝ} (z : Plane)
    (hz : ‖z‖ + ‖lensDisplacement a R η‖ < r) :
    z - lensDisplacement a R η ∈ Metric.ball (0 : Plane) r ∧
      z + lensDisplacement a R η ∈ Metric.ball (0 : Plane) r := by
  constructor
  · simpa only [Metric.mem_ball, dist_zero_right] using (norm_sub_le z _).trans_lt hz
  · simpa only [Metric.mem_ball, dist_zero_right] using (norm_add_le z _).trans_lt hz

theorem centers_mem_ball_uniform (a : Circle) {R η r : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hηR : η < R / 4) (z : Plane)
    (hz : ‖z‖ + ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖ * R < r) :
    z - lensDisplacement a R η ∈ Metric.ball (0 : Plane) r ∧
      z + lensDisplacement a R η ∈ Metric.ball (0 : Plane) r :=
  centers_mem_ball a R η z ((add_le_add le_rfl (lensDisplacement_norm_le a hR hη hηR)).trans_lt hz)

/-- A strict support margin places both entire planar seed supports inside
the prescribed localization ball. -/
theorem lensSeeds_tsupport_subset_ball (a : Circle) {R r : ℝ} (hR : 0 < R)
    (η : ℝ) (z : Plane) (hz : ‖z‖ + ‖lensDisplacement a R η‖ + R < r) :
    tsupport (translate (z - lensDisplacement a R η) (Cutoff.smallW R)) ⊆
        Metric.ball (0 : Plane) r ∧
      tsupport (translate (z + lensDisplacement a R η) (Cutoff.smallW R)) ⊆
        Metric.ball (0 : Plane) r := by
  constructor
  · apply translated_seed_tsupport_subset_ball hR
    exact (add_le_add (norm_sub_le z _) le_rfl).trans_lt hz
  · apply translated_seed_tsupport_subset_ball hR
    exact (add_le_add (norm_add_le z _) le_rfl).trans_lt hz

theorem lensSeeds_tsupport_subset_ball_uniform (a : Circle) {R η r : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hηR : η < R / 4) (z : Plane)
    (hz : ‖z‖ + (1 + ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖) * R < r) :
    tsupport (translate (z - lensDisplacement a R η) (Cutoff.smallW R)) ⊆
        Metric.ball (0 : Plane) r ∧
      tsupport (translate (z + lensDisplacement a R η) (Cutoff.smallW R)) ⊆
        Metric.ball (0 : Plane) r := by
  apply lensSeeds_tsupport_subset_ball a hR η z
  have hd := lensDisplacement_norm_le a hR hη hηR
  nlinarith

/-- The canonical smooth quotient of the actual mixed transport at two
specified physical centers. -/
def centeredMixedTransportSmooth {R : ℝ} (hR : 0 < R) (c₁ c₂ : Plane) : SmoothVector :=
  ofPeriodicPlanar (centeredMixedTransport 1 R c₁ c₂)
    (centeredMixedTransport_contDiff zero_lt_one hR c₁ c₂)
    (centeredMixedTransport_periodic zero_lt_one hR c₁ c₂)

/-- The actual unnormalized mixed physical transport as a smooth quotient field. -/
def mixedTransportSmooth (a : Circle) {R : ℝ} (hR : 0 < R) (η : ℝ) : SmoothVector :=
  ofPeriodicPlanar (mixedTransport a 1 R η) (mixedTransport_contDiff a zero_lt_one hR η)
    (mixedTransport_periodic a zero_lt_one hR η)

/-- The actual normalized periodic kernel divergence as a smooth quotient field. -/
def kernelDivergenceSmooth (a : Circle) (R η : ℝ) : SmoothVector :=
  ofPeriodicPlanar (kernelDivergence a 1 R η) (kernelDivergence_contDiff a zero_lt_one R η)
    (kernelDivergence_periodic a 1 R η)

@[simp] theorem kernelDivergenceSmooth_pullback_first (a : Circle) (R η : ℝ) (p : Plane) :
    pullback (kernelDivergenceSmooth a R η 0).val p =
      ((kernelDivergence a 1 R η p).1 : ℂ) := rfl

@[simp] theorem kernelDivergenceSmooth_pullback_second (a : Circle) (R η : ℝ) (p : Plane) :
    pullback (kernelDivergenceSmooth a R η 1).val p =
      ((kernelDivergence a 1 R η p).2 : ℂ) := rfl

/-- The actual translated mixed transport, embedded into its proved Sobolev
space and then acted on by the actual Leray projection. -/
def projectedMixedInteraction (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) (z : Plane) : TorusSobolev.Sobolev (m : ℝ) :=
  TorusSobolev.projection (m : ℝ)
    (SobolevTranslation.translateSobolev m (mixedTransportSmooth a hR η) z)

/-- Equality of actual smooth quotient fields, exposing both physical
centers before taking their Sobolev realization. -/
theorem translate_mixedTransportSmooth_eq_centered (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) (z : Plane) :
    SobolevTranslation.translateVector (mixedTransportSmooth a hR η) z =
      centeredMixedTransportSmooth hR (z - lensDisplacement a R η)
        (z + lensDisplacement a R η) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  have hp := translated_mixedTransport_eq_centered a 1 R η z p
  fin_cases i
  · exact congrArg (fun v : Plane => (v.1 : ℂ)) hp
  · exact congrArg (fun v : Plane => (v.2 : ℂ)) hp

/-- The H^m interaction is exactly the actual Leray projection of the
actual mixed transport of the two periodized seeds at these centers. -/
theorem projectedMixedInteraction_eq_centered (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) (z : Plane) :
    projectedMixedInteraction m a hR η z = TorusSobolev.projection (m : ℝ)
      (ofSmoothVector m (centeredMixedTransportSmooth hR
        (z - lensDisplacement a R η) (z + lensDisplacement a R η))) := by
  unfold projectedMixedInteraction SobolevTranslation.translateSobolev
  rw [translate_mixedTransportSmooth_eq_centered]

theorem translated_kernelSobolev_eq (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) (hsmall : 2 * packetRadius a R η < 1) (z : Plane) :
    SobolevTranslation.translateSobolev m (kernelDivergenceSmooth a R η) z =
      (LensKernel.mass R η)⁻¹ •
        SobolevTranslation.translateSobolev m (mixedTransportSmooth a hR η) z := by
  apply Subtype.ext
  change TorusFourier.ofContinuous (vectorContinuous
      (SobolevTranslation.translateVector (kernelDivergenceSmooth a R η) z)) =
    (LensKernel.mass R η)⁻¹ • TorusFourier.ofContinuous (vectorContinuous
      (SobolevTranslation.translateVector (mixedTransportSmooth a hR η) z))
  rw [← LocalTorusForcing.ofContinuous_real_smul]
  congr 1
  ext q i
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  fin_cases i
  · change ((kernelDivergence a 1 R η (p - z)).1 : ℂ) =
      (LensKernel.mass R η)⁻¹ • ((mixedTransport a 1 R η (p - z)).1 : ℂ)
    rw [kernelDivergence_eq_normalized_transport a zero_lt_one hR η hsmall]
    simp [Complex.real_smul]
  · change ((kernelDivergence a 1 R η (p - z)).2 : ℂ) =
      (LensKernel.mass R η)⁻¹ • ((mixedTransport a 1 R η (p - z)).2 : ℂ)
    rw [kernelDivergence_eq_normalized_transport a zero_lt_one hR η hsmall]
    simp [Complex.real_smul]

/-- Exact normalization of the translated actual projected kernel in H^m.
The scalar is the inverse of the genuine planar lens mass. -/
theorem projected_translated_kernel_eq (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) (hsmall : 2 * packetRadius a R η < 1) (z : Plane) :
    TorusSobolev.projection (m : ℝ)
      (SobolevTranslation.translateSobolev m (kernelDivergenceSmooth a R η) z) =
      (LensKernel.mass R η)⁻¹ • projectedMixedInteraction m a hR η z := by
  rw [translated_kernelSobolev_eq m a hR η hsmall]
  exact ((TorusSobolev.projection (m : ℝ)).restrictScalars ℝ).map_smul _ _

theorem projected_translated_kernel_eq_uniform (m : ℕ) (a : Circle) {R η : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hηR : η < R / 4)
    (hsmall : 2 * ((1 + ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖) * R) < 1)
    (z : Plane) :
    TorusSobolev.projection (m : ℝ)
      (SobolevTranslation.translateSobolev m (kernelDivergenceSmooth a R η) z) =
      (LensKernel.mass R η)⁻¹ • projectedMixedInteraction m a hR η z :=
  projected_translated_kernel_eq m a hR η
    ((mul_le_mul_of_nonneg_left (packetRadius_le_uniform a hR hη hηR) (by norm_num)).trans_lt hsmall) z

/-- The center parameter is genuinely continuous in the actual H^m norm. -/
theorem continuous_projectedMixedInteraction (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) : Continuous (projectedMixedInteraction m a hR η) :=
  (TorusSobolev.projection (m : ℝ)).continuous.comp
    (SobolevTranslation.continuous_translateSobolev m (mixedTransportSmooth a hR η))

end FlowAnalysis.TranslatedInteractions
