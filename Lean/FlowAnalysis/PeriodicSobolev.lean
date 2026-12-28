module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Periodization

@[expose] public section

/-!
# Actual finite-order derivative L² estimates on a period cell

The quantities below are Lebesgue integrals of actual derivatives over the
fundamental square. Their integrability is proved from continuity and
compactness. Uniform convergence implies convergence of these integrals by
an explicit finite-volume estimate; no Sobolev embedding or identification
with a Fourier coefficient space is assumed.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace FlowAnalysis.PeriodicSobolev

open FlowAnalysis.Periodization FlowAnalysis.Concentration

abbrev Plane := ℝ × ℝ

theorem cell_volume_real {L : ℝ} (hL : 0 < L) : volume.real (cell L) = L ^ 2 := by
  rw [measureReal_def, cell, Icc_prod_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, MeasureTheory.Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hL.le]
  ring

theorem integrableOn_sq_error (L : ℝ) {f g : Plane → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    IntegrableOn (fun p => ‖f p - g p‖ ^ 2) (cell L) :=
  (((hf.sub hg).norm).pow 2).continuousOn.integrableOn_compact (isCompact_cell L)

theorem integral_sq_error_nonneg (L : ℝ) (f g : Plane → ℝ) :
    0 ≤ ∫ p in cell L, ‖f p - g p‖ ^ 2 :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- The concrete estimate: squared L² error is at most `L² δ²`. -/
theorem integral_sq_error_le {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ)
    {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hbound : ∀ p ∈ cell L, ‖f p - g p‖ ≤ δ) :
    (∫ p in cell L, ‖f p - g p‖ ^ 2) ≤ L ^ 2 * δ ^ 2 := by
  calc
    _ ≤ ∫ _p in cell L, δ ^ 2 :=
      setIntegral_mono_on (integrableOn_sq_error L hf hg)
        (continuous_const.continuousOn.integrableOn_compact (isCompact_cell L))
        (isCompact_cell L).measurableSet (fun p hp => by
          have hh := hbound p hp
          nlinarith [norm_nonneg (f p - g p)])
    _ = _ := by rw [setIntegral_const, smul_eq_mul, cell_volume_real hL]

/-- Uniform convergence yields actual squared L² convergence over the
period cell, for arbitrary filters. -/
theorem tendsto_integral_sq_error {L : ℝ} (hL : 0 < L)
    {ι : Type*} {l : Filter ι} {F : ι → Plane → ℝ} {f : Plane → ℝ}
    (hF : ∀ i, Continuous (F i)) (hf : Continuous f)
    (hlim : TendstoUniformly F f l) :
    Tendsto (fun i => ∫ p in cell L, ‖F i p - f p‖ ^ 2) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := L ^ 2
  have hM : 0 ≤ M := sq_nonneg _
  let δ := min 1 (ε / (M + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (M + 1) ≤ ε :=
    (le_div_iff₀ (by linarith : 0 < M + 1)).mp (min_le_right _ _)
  have hsq : δ ^ 2 ≤ δ := by nlinarith
  have hsmall : L ^ 2 * δ ^ 2 < ε := by
    have hh := mul_le_mul_of_nonneg_left hsq hM
    change M * δ ^ 2 < ε
    nlinarith
  filter_upwards [Metric.tendstoUniformly_iff.mp hlim δ hδ] with i hi
  have hb : ∀ p ∈ cell L, ‖F i p - f p‖ ≤ δ := by
    intro p _
    simpa only [dist_eq_norm, norm_sub_rev] using (hi p).le
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (integral_sq_error_nonneg L (F i) f)]
  exact (integral_sq_error_le hL hδ.le (hF i) hf hb).trans_lt hsmall

/-- The corresponding actual L² norm is the square root of the verified integral. -/
theorem tendsto_sqrt_integral_sq_error {L : ℝ} (hL : 0 < L)
    {ι : Type*} {l : Filter ι} {F : ι → Plane → ℝ} {f : Plane → ℝ}
    (hF : ∀ i, Continuous (F i)) (hf : Continuous f)
    (hlim : TendstoUniformly F f l) :
    Tendsto (fun i => Real.sqrt (∫ p in cell L, ‖F i p - f p‖ ^ 2)) l (𝓝 0) := by
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
    (tendsto_integral_sq_error hL hF hf hlim)

noncomputable def finiteDerivativeEnergy {D : Type*} [Fintype D]
    (L : ℝ) (directions : D → List Plane) (f g : Plane → ℝ) : ℝ :=
  ∑ d, ∫ p in cell L,
    ‖directionalWord (directions d) f p - directionalWord (directions d) g p‖ ^ 2

theorem finiteDerivativeEnergy_nonneg {D : Type*} [Fintype D]
    (L : ℝ) (directions : D → List Plane) (f g : Plane → ℝ) :
    0 ≤ finiteDerivativeEnergy L directions f g :=
  Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))

theorem finiteDerivativeEnergy_le {D : Type*} [Fintype D]
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (directions : D → List Plane)
    {f g : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hbound : ∀ d p, p ∈ cell L →
      ‖directionalWord (directions d) f p - directionalWord (directions d) g p‖ ≤ δ) :
    finiteDerivativeEnergy L directions f g ≤ (Fintype.card D : ℝ) * (L ^ 2 * δ ^ 2) := by
  calc
    _ ≤ ∑ _d : D, L ^ 2 * δ ^ 2 := Finset.sum_le_sum (fun d _ =>
      integral_sq_error_le hL hδ
        (contDiff_directionalWord hf (directions d)).continuous
        (contDiff_directionalWord hg (directions d)).continuous (hbound d))
    _ = _ := by simp

theorem tendsto_finiteDerivativeEnergy {L : ℝ} (hL : 0 < L)
    {ι D : Type*} [Fintype D] {l : Filter ι} {F : ι → Plane → ℝ} {f : Plane → ℝ}
    (hF : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i)) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (directions : D → List Plane)
    (hlim : ∀ d, TendstoUniformly (fun i => directionalWord (directions d) (F i))
      (directionalWord (directions d) f) l) :
    Tendsto (fun i => finiteDerivativeEnergy L directions (F i) f) l (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ (fun d _ =>
    tendsto_integral_sq_error hL
      (fun i => (contDiff_directionalWord (hF i) (directions d)).continuous)
      (contDiff_directionalWord hf (directions d)).continuous (hlim d))
  simpa only [finiteDerivativeEnergy, Finset.sum_const_zero] using h

/-- All two-dimensional multiindices of total order at most `m`. -/
abbrev MultiIndex (m : ℕ) := {ab : Fin (m + 1) × Fin (m + 1) // ab.1.val + ab.2.val ≤ m}

def coordinateWord (m : ℕ) (ab : MultiIndex m) : List Plane :=
  List.replicate ab.val.1.val (1, 0) ++ List.replicate ab.val.2.val (0, 1)

/-- The standard finite integer-order derivative energy on the cell,
written directly with genuine coordinate derivatives and Lebesgue integrals. -/
noncomputable def sobolevDerivativeEnergy (m : ℕ) (L : ℝ) (f g : Plane → ℝ) : ℝ :=
  finiteDerivativeEnergy L (coordinateWord m) f g

theorem tendsto_sobolevDerivativeEnergy {L : ℝ} (hL : 0 < L)
    {ι : Type*} {l : Filter ι} {F : ι → Plane → ℝ} {f : Plane → ℝ}
    (hF : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i)) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hlim : ∀ vs : List Plane, TendstoUniformly (fun i => directionalWord vs (F i))
      (directionalWord vs f) l) (m : ℕ) :
    Tendsto (fun i => sobolevDerivativeEnergy m L (F i) f) l (𝓝 0) :=
  tendsto_finiteDerivativeEnergy hL hF hf (coordinateWord m) (fun _ => hlim _)

end FlowAnalysis.PeriodicSobolev
