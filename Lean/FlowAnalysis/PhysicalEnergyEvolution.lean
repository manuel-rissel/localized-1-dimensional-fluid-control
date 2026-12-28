module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalEnergy
public import FlowAnalysis.ScaledEstimates

@[expose] public section

/-!
# Energy evolution from actual physical equations

The derivative of the actual L2 energy is calculated by the Hilbert-space
chain rule. The proved integration-by-parts cancellation and
viscous positivity then give energy inequalities from the physical equation
itself. No energy inequality is included among the PDE hypotheses.

Solution existence and time regularity are explicit inputs. The estimates
here concern actual L2 norms; higher-order uniform estimates remain separate.
-/

noncomputable section

namespace FlowAnalysis.PhysicalEnergyEvolution

open Filter Set
open scoped Topology
open TorusFourier TorusSobolev SobolevLens CoreTransportSobolev Periodization
open PhysicalStress PhysicalQuadratic ViscousProfiles PhysicalScaling PhysicalEnergy

abbrev Plane := ℝ × ℝ

section Hilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem real_inner_symm (x y : X) : (inner ℂ x y).re = (inner ℂ y x).re := by
  simpa only [RCLike.re_eq_complex_re] using inner_re_symm (𝕜 := ℂ) x y

theorem complex_real_inner_smul_left (c : ℝ) (x y : X) :
    (inner ℂ (c • x) y).re = c * (inner ℂ x y).re := by
  rw [inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul]

/-- The actual energy derivative at every point, including points where
the state is zero. Thus there is no differentiation of a raw norm at zero. -/
theorem norm_sq_hasDerivAt {w : ℝ → X} {wdot : X} {r : ℝ}
    (hw : HasDerivAt w wdot r) :
    HasDerivAt (fun t => ‖w t‖ ^ 2) (2 * (inner ℂ wdot (w r)).re) r := by
  have hi := hw.inner ℂ hw
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hi
  have hsym := real_inner_symm (w r) wdot
  convert hr using 1
  · funext t
    exact (complex_inner_self_re (w t)).symm
  · change 2 * (inner ℂ wdot (w r)).re =
      (inner ℂ (w r) wdot + inner ℂ wdot (w r)).re
    rw [Complex.add_re, hsym]
    ring

theorem abs_real_inner_le_norm (x y : X) :
    |(inner ℂ x y).re| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y)

/-- The elementary energy inequality isolates exactly the pairing facts
that are subsequently proved for the genuine physical operators. -/
theorem energy_pairing_bound (x xdot q a b g : X) {δ ν C : ℝ}
    (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (heq : xdot + q + δ • (ν • a) + δ • b = g)
    (hq : |(inner ℂ q x).re| ≤ C * ‖x‖ ^ 2)
    (ha : 0 ≤ (inner ℂ a x).re)
    (hb : (inner ℂ b x).re = 0) :
    2 * (inner ℂ xdot x).re ≤ (2 * C + 1) * ‖x‖ ^ 2 + ‖g‖ ^ 2 := by
  have hh := congrArg (fun y : X => (inner ℂ y x).re) heq
  simp only [inner_add_left, Complex.add_re, complex_real_inner_smul_left, hb, mul_zero, add_zero] at hh
  have hqneg : -(C * ‖x‖ ^ 2) ≤ (inner ℂ q x).re := (abs_le.mp hq).1
  have hg := (le_abs_self (inner ℂ g x).re).trans (abs_real_inner_le_norm g x)
  have hpositive : 0 ≤ δ * (ν * (inner ℂ a x).re) := by positivity
  nlinarith [sq_nonneg (‖g‖ - ‖x‖)]

end Hilbert

/-- The genuine perturbation equation gives its L2 energy derivative bound.
The convective and viscous pairing conditions are proved, not assumed. -/
theorem physical_energy_derivative_bound (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hUd : ∀ p, divergence U p = 0) (hwd : ∀ p, divergence w p = 0)
    (wdot g : TorusL2) {δ ν : ℝ} (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (heq : wdot + (projectedMixed m U w hU hw hUp hwp).val +
      δ • (ν • (viscousSobolev m w hw hwp).val) +
      δ • (selfConvection m w hw hwp).val = g) :
    2 * (inner ℂ wdot (planarSobolev m w hw hwp).val).re ≤
      (4 * derivativeBound U + 1) * ‖(planarSobolev m w hw hwp).val‖ ^ 2 + ‖g‖ ^ 2 := by
  have h := energy_pairing_bound (planarSobolev m w hw hwp).val wdot
    (projectedMixed m U w hU hw hUp hwp).val (viscousSobolev m w hw hwp).val
    (selfConvection m w hw hwp).val g hδ hν heq
    (projectedMixed_energy_bound m U w hU hw hUp hwp hUd hwd)
    (viscousSobolev_pairing_nonneg m w hw hwp)
    (by rw [selfConvection_inner_zero m w hw hwp hwd, Complex.zero_re])
  convert h using 1
  ring

/-- In particular the inviscid linearized equation with a residual has the
same estimate. This is the energy inequality used for the pulse error. -/
theorem linearized_energy_derivative_bound (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hUd : ∀ p, divergence U p = 0) (hwd : ∀ p, divergence w p = 0)
    (wdot g : TorusL2)
    (heq : wdot + (projectedMixed m U w hU hw hUp hwp).val = g) :
    2 * (inner ℂ wdot (planarSobolev m w hw hwp).val).re ≤
      (4 * derivativeBound U + 1) * ‖(planarSobolev m w hw hwp).val‖ ^ 2 + ‖g‖ ^ 2 :=
  physical_energy_derivative_bound m U w hU hw hUp hwp hUd hwd wdot g
    (δ := 0) (ν := 0) le_rfl le_rfl (by simpa only [zero_smul, add_zero] using heq)

/-- Norm error for an actual smooth periodic linearized trajectory. The
coefficient D bounds the actual background derivative; the forcing is the
actual residual. The conclusion follows from the proved energy identity. -/
theorem linearized_norm_error_le (m : ℕ) (U w : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hUd : ∀ t p, divergence (U t) p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (wdot g : ℝ → TorusL2) {D K σ : ℝ}
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => (planarSobolev m (w r) (hw r) (hwp r)).val) (wdot t) t)
    (hstart : (planarSobolev m (w 0) (hw 0) (hwp 0)).val = 0)
    (heq : ∀ t ∈ Ico (0 : ℝ) 1,
      wdot t + (projectedMixed m (U t) (w t) (hU t) (hw t) (hUp t) (hwp t)).val = g t)
    (hforcing : ∀ t ∈ Ico (0 : ℝ) 1, ‖g t‖ ≤ σ * K) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(planarSobolev m (w t) (hw t) (hwp t)).val‖ ≤
        σ * ScaledEstimates.errorConstant (4 * D + 1) (K ^ 2) := by
  let z : ℝ → TorusL2 := fun t => (planarSobolev m (w t) (hw t) (hwp t)).val
  let E : ℝ → ℝ := fun t => ‖z t‖ ^ 2
  let d : ℝ → ℝ := fun t => 2 * (inner ℂ (wdot t) (z t)).re
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt E (d t) t :=
    fun t ht => norm_sq_hasDerivAt (htime t ht)
  have hE : ContinuousOn E (Icc (0 : ℝ) 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hslope : ScaledEstimates.RightSlopeBound E d :=
    ScaledEstimates.rightSlopeBound_of_hasDerivAt (fun t ht => hd t ⟨ht.1, ht.2.le⟩)
  have henergy : ∀ t ∈ Ico (0 : ℝ) 1,
      d t ≤ (4 * D + 1) * E t + σ ^ 2 * K ^ 2 := by
    intro t ht
    have hp := linearized_energy_derivative_bound m (U t) (w t) (hU t) (hw t)
      (hUp t) (hwp t) (hUd t) (hwd t) (wdot t) (g t) (heq t ht)
    have hg : ‖g t‖ ^ 2 ≤ σ ^ 2 * K ^ 2 := by
      simpa only [mul_pow] using
        (sq_le_sq₀ (norm_nonneg (g t)) (mul_nonneg hσ hK)).mpr (hforcing t ht)
    have hcoef : (4 * derivativeBound (U t) + 1) * ‖z t‖ ^ 2 ≤
        (4 * D + 1) * ‖z t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hbackground t ht]) (sq_nonneg _)
    exact hp.trans (add_le_add hcoef hg)
  have hb := ScaledEstimates.norm_error_le_of_energy
    (u := z) (v := fun _ => 0) (E := E) (d := d)
    hE hslope (by positivity : 0 ≤ 4 * D + 1) (sq_nonneg K) hσ
    (by change ‖(planarSobolev m (w 0) (hw 0) (hwp 0)).val‖ ^ 2 ≤ 0
        rw [hstart, norm_zero, zero_pow (by norm_num : 2 ≠ 0)])
    (fun _ _ => by simp only [sub_zero]; exact le_rfl) henergy
  intro t ht
  simpa only [sub_zero] using hb t ht

/-- Parameter-independent L2 bound for the actual rescaled perturbation
equation. The nonlinear self term cancels and nonnegative viscosity can be
discarded, so no smallness assumption on delta or viscosity is needed. -/
theorem physical_norm_le_of_equation (m : ℕ) (U w : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hUd : ∀ t p, divergence (U t) p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (wdot g : ℝ → TorusL2) {D F M₀ δ ν : ℝ}
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hM₀ : 0 ≤ M₀) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => (planarSobolev m (w r) (hw r) (hwp r)).val) (wdot t) t)
    (hstart : ‖(planarSobolev m (w 0) (hw 0) (hwp 0)).val‖ ≤ M₀)
    (heq : ∀ t ∈ Ico (0 : ℝ) 1,
      wdot t + (projectedMixed m (U t) (w t) (hU t) (hw t) (hUp t) (hwp t)).val +
        δ • (ν • (viscousSobolev m (w t) (hw t) (hwp t)).val) +
        δ • (selfConvection m (w t) (hw t) (hwp t)).val = g t)
    (hforcing : ∀ t ∈ Ico (0 : ℝ) 1, ‖g t‖ ≤ F) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(planarSobolev m (w t) (hw t) (hwp t)).val‖ ≤
        Real.sqrt (ScaledEstimates.highBound (M₀ ^ 2) (4 * D + 1) (F ^ 2)) := by
  let z : ℝ → TorusL2 := fun t => (planarSobolev m (w t) (hw t) (hwp t)).val
  let E : ℝ → ℝ := fun t => ‖z t‖ ^ 2
  let d : ℝ → ℝ := fun t => 2 * (inner ℂ (wdot t) (z t)).re
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt E (d t) t :=
    fun t ht => norm_sq_hasDerivAt (htime t ht)
  have hE : ContinuousOn E (Icc (0 : ℝ) 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hslope : ScaledEstimates.RightSlopeBound E d :=
    ScaledEstimates.rightSlopeBound_of_hasDerivAt (fun t ht => hd t ⟨ht.1, ht.2.le⟩)
  apply ScaledEstimates.norm_le_of_high_energy
    (u := z) (y := E) (d := d) (C := 0) (δ := 0)
    hE hslope (sq_nonneg M₀) (by positivity) le_rfl (sq_nonneg F) le_rfl
  · exact (sq_le_sq₀ (norm_nonneg _) hM₀).mpr hstart
  · exact (ScaledEstimates.parameterThreshold_pos (sq_nonneg M₀) le_rfl
      (sq_nonneg F) (4 * D + 1)).le
  · intro t ht
    have hp := physical_energy_derivative_bound m (U t) (w t) (hU t) (hw t)
      (hUp t) (hwp t) (hUd t) (hwd t) (wdot t) (g t) hδ hν (heq t ht)
    have hg := (sq_le_sq₀ (norm_nonneg (g t)) hF).mpr (hforcing t ht)
    have hcoef : (4 * derivativeBound (U t) + 1) * ‖z t‖ ^ 2 ≤
        (4 * D + 1) * ‖z t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hbackground t ht]) (sq_nonneg _)
    simpa only [zero_mul, add_zero] using hp.trans (add_le_add hcoef hg)
  · exact fun _ _ => le_rfl

end FlowAnalysis.PhysicalEnergyEvolution
