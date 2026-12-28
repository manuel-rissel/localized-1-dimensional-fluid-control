module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ActuatorMean
public import FlowAnalysis.PhysicalScaling

@[expose] public section

/-!
# Actual L2 energy identities for smooth periodic physical fields

The transport cancellation is proved from genuine physical differentiation,
actual quotient Haar integration, and the actual L2 inner product. No energy
inequality is a premise. The full Leray projection is removed using its
proved self-adjointness and physical solenoidality of the test field.
-/

noncomputable section

namespace FlowAnalysis.PhysicalEnergy

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev TorusSmooth
open SmoothSobolev SobolevLens CoreTransportSobolev PhysicalStress Periodization
open TorusSolenoidal TorusDerivatives TorusLaplacian PhysicalQuadratic ViscousProfiles
open scoped ComplexConjugate

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def unitCell : Set Plane := Icc (0, 0) (1, 1)

def dot (x y : Plane) : ℝ := x.1 * y.1 + x.2 * y.2

/-- Physical Euclidean energy density. The existing norm on the Cartesian
product Plane is a maximum norm, so its square is not used for this density. -/
def energyDensity (v : Plane → Plane) (p : Plane) : ℝ := (v p).1 ^ 2 + (v p).2 ^ 2

abbrev physicalL2 (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) : TorusL2 :=
  vectorL2 (ofPeriodicPlanar u hu hp)

theorem complex_inner_self_re {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x : X) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  simpa only [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem dot_contDiff {u v : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => dot (u p) (v p)) :=
  (hu.fst.mul hv.fst).add (hu.snd.mul hv.snd)

theorem energyDensity_contDiff {v : Plane → Plane}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) : ContDiff ℝ (⊤ : ℕ∞) (energyDensity v) :=
  (hv.fst.pow 2).add (hv.snd.pow 2)

/-- The Hilbert inner product of the actual component L2 classes is the
Bochner integral of the pointwise Euclidean inner product. -/
theorem ofContinuous_inner (f g : C(Torus, Coefficient)) :
    inner ℂ (ofContinuous f) (ofContinuous g) =
      ∫ q : Torus, inner ℂ (f q) (g q) := by
  rw [PiLp.inner_apply]
  simp_rw [PiLp.inner_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ofContinuous_component_ae f i, ofContinuous_component_ae g i] with q hf hg
    rw [hf, hg]
  · intro i hi
    have hcont : Continuous (fun q : Torus => inner ℂ (f q i) (g q i)) := by fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem physical_point_inner (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (p : Plane) :
    inner ℂ (vectorContinuous (ofPeriodicPlanar u hu hup) (LocalTorusForcing.toTorus p))
      (vectorContinuous (ofPeriodicPlanar v hv hvp) (LocalTorusForcing.toTorus p)) =
      (dot (u p) (v p) : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change inner ℂ ((u p).1 : ℂ) ((v p).1 : ℂ) +
    inner ℂ ((u p).2 : ℂ) ((v p).2 : ℂ) = (dot (u p) (v p) : ℂ)
  simp only [RCLike.inner_apply, Complex.conj_ofReal, dot, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

/-- The actual complex L2 pairing of real periodic fields is the real
physical dot-product integral over a genuine unit fundamental cell. -/
theorem physicalL2_inner (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    inner ℂ (physicalL2 u hu hup) (physicalL2 v hv hvp) =
      (((∫ p in unitCell, dot (u p) (v p)) : ℝ) : ℂ) := by
  change inner ℂ (ofContinuous (vectorContinuous (ofPeriodicPlanar u hu hup)))
    (ofContinuous (vectorContinuous (ofPeriodicPlanar v hv hvp))) = _
  rw [ofContinuous_inner,
    TorusIntegration.integral_eq_cell _ (by fun_prop) 0 0]
  simp only [zero_add]
  calc
    _ = ∫ p in unitCell, (dot (u p) (v p) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro p hp
      exact physical_point_inner u v hu hv hup hvp p
    _ = _ := integral_complex_ofReal

theorem physicalL2_inner_re (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    (inner ℂ (physicalL2 u hu hup) (physicalL2 v hv hvp)).re =
      ∫ p in unitCell, dot (u p) (v p) := by
  rw [physicalL2_inner, Complex.ofReal_re]

theorem physicalL2_norm_sq (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    ‖physicalL2 v hv hvp‖ ^ 2 = ∫ p in unitCell, energyDensity v p := by
  have h := physicalL2_inner_re v v hv hv hvp hvp
  rw [complex_inner_self_re] at h
  simpa only [dot, energyDensity, pow_two] using h

/-- The actual cell integral of a smooth periodic physical divergence
vanishes. This is obtained from the proved quotient differentiation law
at the zero Fourier frequency, followed by the genuine cell formula. -/
theorem divergence_integral_zero (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p) :
    (∫ p in unitCell, PhysicalStress.divergence u p) = 0 := by
  have hz : (∫ q : Torus, (divergenceScalar (ofPeriodicPlanar u hu hp)).val q) = 0 := by
    simpa [UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourier_zero, frequencyDivergence]
      using divergenceScalar_fourier (ofPeriodicPlanar u hu hp) 0
  rw [TorusIntegration.integral_eq_cell _
    (divergenceScalar (ofPeriodicPlanar u hu hp)).val.continuous 0 0] at hz
  simp only [zero_add] at hz
  have heq : (fun p => (divergenceScalar (ofPeriodicPlanar u hu hp)).val
      (LocalTorusForcing.toTorus p)) = fun p => (PhysicalStress.divergence u p : ℂ) := by
    funext p
    exact ofPeriodicPlanar_divergence u hu hp p
  rw [heq, integral_complex_ofReal] at hz
  exact_mod_cast hz

theorem directional_square {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (d : Plane) :
    directional (fun q => (f q) ^ 2) d p = 2 * f p * directional f d p := by
  simp only [pow_two]
  rw [directional_mul hf hf]
  ring

theorem directional_energyDensity {v : Plane → Plane} {p : Plane}
    (hv : DifferentiableAt ℝ v p) (d : Plane) :
    directional (energyDensity v) d p =
      2 * (v p).1 * directional (fun q => (v q).1) d p +
        2 * (v p).2 * directional (fun q => (v q).2) d p := by
  unfold energyDensity
  rw [directional_add (hv.fst.fun_pow 2) (hv.snd.fun_pow 2),
    directional_square hv.fst, directional_square hv.snd]

def energyFlux (u v : Plane → Plane) (p : Plane) : Plane := energyDensity v p • u p

theorem energyFlux_contDiff {u v : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (energyFlux u v) := (energyDensity_contDiff hv).smul hu

theorem energyFlux_periodic {u v : Plane → Plane}
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (p : Plane) (n : Lattice) :
    energyFlux u v (p + shift 1 n) = energyFlux u v p := by
  simp only [energyFlux, energyDensity, hup, hvp]

/-- The product-rule identity behind transport skew cancellation. -/
theorem energyFlux_divergence {u v : Plane → Plane} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    PhysicalStress.divergence (energyFlux u v) p =
      2 * dot (transport u v p) (v p) + energyDensity v p * PhysicalStress.divergence u p := by
  have he : DifferentiableAt ℝ (energyDensity v) p := (hv.fst.pow 2).add (hv.snd.pow 2)
  change directional (fun q => energyDensity v q * (u q).1) (1, 0) p +
    directional (fun q => energyDensity v q * (u q).2) (0, 1) p = _
  rw [directional_mul he hu.fst, directional_mul he hu.snd,
    directional_energyDensity hv, directional_energyDensity hv]
  simp only [dot, transport_first hv, transport_second hv, PhysicalStress.divergence]
  ring

/-- Actual physical transport has zero energy integral when its transporting
velocity is solenoidal. No solenoidality of the transported field is needed. -/
theorem transport_energy_integral_zero (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdiv : ∀ p, PhysicalStress.divergence u p = 0) :
    (∫ p in unitCell, dot (transport u v p) (v p)) = 0 := by
  have hz := divergence_integral_zero (energyFlux u v) (energyFlux_contDiff hu hv)
    (energyFlux_periodic hup hvp)
  have heq : (fun p => PhysicalStress.divergence (energyFlux u v) p) =
      fun p => 2 * dot (transport u v p) (v p) := by
    funext p
    rw [energyFlux_divergence (hu.differentiable (by simp) p) (hv.differentiable (by simp) p),
      hdiv p, mul_zero, add_zero]
  rw [heq, integral_const_mul] at hz
  linarith

theorem transport_inner_zero (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdiv : ∀ p, PhysicalStress.divergence u p = 0) :
    inner ℂ (physicalL2 (transport u v) (transport_contDiff hu hv) (transport_periodic hup hvp))
      (physicalL2 v hv hvp) = 0 := by
  rw [physicalL2_inner, transport_energy_integral_zero u v hu hv hup hvp hdiv,
    Complex.ofReal_zero]

/-- The genuine projected Navier--Stokes transport is skew in actual L2.
The transporting field is solenoidal for integration by parts, and the
transported/test field is solenoidal for removing the actual Leray map. -/
theorem projectedTransport_inner_zero (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdu : ∀ p, PhysicalStress.divergence u p = 0)
    (hdv : ∀ p, PhysicalStress.divergence v p = 0) :
    inner ℂ (projectedTransport m u v hu hv hup hvp).1 (planarSobolev m v hv hvp).1 = 0 := by
  change inner ℂ (leray (physicalL2 (transport u v) (transport_contDiff hu hv)
    (transport_periodic hup hvp))) (physicalL2 v hv hvp) = 0
  rw [leray_self_adjoint, leray_ofPeriodicPlanar_of_divergence_zero v hv hvp hdv]
  exact transport_inner_zero u v hu hv hup hvp hdu

theorem selfConvection_inner_zero (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hdiv : ∀ p, PhysicalStress.divergence u p = 0) :
    inner ℂ (selfConvection m u hu hp).1 (planarSobolev m u hu hp).1 = 0 :=
  projectedTransport_inner_zero m u u hu hu hp hp hdiv hdiv

/-- Actual coordinate derivatives of a smooth quotient field, in L2. -/
def coordinateL2 (u : SmoothVector) (j : Fin 2) : TorusL2 :=
  vectorL2 (vectorDerivativeWord u [j])

theorem coordinateL2_fourier (u : SmoothVector) (j : Fin 2) (k : Frequency) :
    fourier (coordinateL2 u j) k = symbol k j • fourier (vectorL2 u) k := by
  ext i
  simpa only [coordinateL2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, PiLp.smul_apply, smul_eq_mul] using vectorL2_derivativeWord_fourier u [j] k i

theorem symbol_conj (k : Frequency) (j : Fin 2) : conj (symbol k j) = -symbol k j := by
  simp only [symbol, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring

theorem stokes_coefficient_pairing (k : Frequency) (a b : Coefficient) :
    inner ℂ (stokesSymbol k • a) b =
      inner ℂ (symbol k 0 • a) (symbol k 0 • b) +
        inner ℂ (symbol k 1 • a) (symbol k 1 • b) := by
  simp only [inner_smul_left, inner_smul_right, stokesSymbol,
    map_sub, map_neg, map_pow, symbol_conj]
  ring

/-- Integration by parts for the actual smooth negative Laplacian,
proved from actual spatial derivative Fourier laws and Hilbert Parseval. -/
theorem negativeLaplacianSmooth_inner (u v : SmoothVector) :
    inner ℂ (vectorL2 (negativeLaplacianSmooth u)) (vectorL2 v) =
      inner ℂ (coordinateL2 u 0) (coordinateL2 v 0) +
        inner ℂ (coordinateL2 u 1) (coordinateL2 v 1) := by
  calc
    _ = ∑' k, inner ℂ (fourier (vectorL2 (negativeLaplacianSmooth u)) k)
        (fourier (vectorL2 v) k) := by
      rw [← fourier.inner_map_map, lp.inner_eq_tsum]
    _ = ∑' k, (inner ℂ (fourier (coordinateL2 u 0) k) (fourier (coordinateL2 v 0) k) +
        inner ℂ (fourier (coordinateL2 u 1) k) (fourier (coordinateL2 v 1) k)) := by
      apply tsum_congr
      intro k
      rw [negativeLaplacianSmooth_fourier, coordinateL2_fourier, coordinateL2_fourier,
        coordinateL2_fourier, coordinateL2_fourier]
      exact stokes_coefficient_pairing k _ _
    _ = (∑' k, inner ℂ (fourier (coordinateL2 u 0) k) (fourier (coordinateL2 v 0) k)) +
        (∑' k, inner ℂ (fourier (coordinateL2 u 1) k) (fourier (coordinateL2 v 1) k)) :=
      (lp.summable_inner (fourier (coordinateL2 u 0)) (fourier (coordinateL2 v 0))).tsum_add
        (lp.summable_inner (fourier (coordinateL2 u 1)) (fourier (coordinateL2 v 1)))
    _ = _ := by rw [← lp.inner_eq_tsum, ← lp.inner_eq_tsum,
      fourier.inner_map_map, fourier.inner_map_map]

theorem negativeLaplacianSmooth_dissipation (u : SmoothVector) :
    (inner ℂ (vectorL2 (negativeLaplacianSmooth u)) (vectorL2 u)).re =
      ‖coordinateL2 u 0‖ ^ 2 + ‖coordinateL2 u 1‖ ^ 2 := by
  rw [negativeLaplacianSmooth_inner, Complex.add_re,
    complex_inner_self_re, complex_inner_self_re]

/-- The actual physical viscous profile dissipates the sum of the two
genuine coordinate-derivative L2 energies. No solenoidality is needed
for this negative-Laplacian identity itself. -/
theorem viscousSobolev_dissipation (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p) :
    (inner ℂ (viscousSobolev m u hu hp).1 (planarSobolev m u hu hp).1).re =
      ‖coordinateL2 (ofPeriodicPlanar u hu hp) 0‖ ^ 2 +
        ‖coordinateL2 (ofPeriodicPlanar u hu hp) 1‖ ^ 2 := by
  rw [viscousSobolev_eq_smooth]
  exact negativeLaplacianSmooth_dissipation (ofPeriodicPlanar u hu hp)

theorem viscousSobolev_pairing_nonneg (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p) :
    0 ≤ (inner ℂ (viscousSobolev m u hu hp).1 (planarSobolev m u hu hp).1).re := by
  rw [viscousSobolev_dissipation]
  positivity

/-- The actual supremum of the physical Frechet derivative operator norm
on a unit fundamental cell. Smoothness proves finiteness below. -/
def derivativeBound (U : Plane → Plane) : ℝ :=
  sSup ((fun p => ‖fderiv ℝ U p‖) '' unitCell)

theorem norm_fderiv_le_derivativeBound (U : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) {p : Plane} (hp : p ∈ unitCell) :
    ‖fderiv ℝ U p‖ ≤ derivativeBound U := by
  apply le_csSup
  · exact isCompact_Icc.bddAbove_image
      ((hU.continuous_fderiv (by simp)).norm.continuousOn)
  · exact mem_image_of_mem _ hp

theorem derivativeBound_nonneg (U : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) : 0 ≤ derivativeBound U := by
  have h0 : (0 : Plane) ∈ unitCell := by simp [unitCell, Prod.le_def]
  exact (norm_nonneg _).trans (norm_fderiv_le_derivativeBound U hU h0)

theorem abs_dot_le_two_norm_mul (x y : Plane) : |dot x y| ≤ 2 * ‖x‖ * ‖y‖ := by
  have hx₁ : |x.1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le x
  have hx₂ : |x.2| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le x
  have hy₁ : |y.1| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le y
  have hy₂ : |y.2| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le y
  calc
    |dot x y| ≤ |x.1 * y.1| + |x.2 * y.2| := abs_add_le _ _
    _ = |x.1| * |y.1| + |x.2| * |y.2| := by rw [abs_mul, abs_mul]
    _ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ := add_le_add
      (mul_le_mul hx₁ hy₁ (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul hx₂ hy₂ (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem plane_norm_sq_le_dot_self (x : Plane) : ‖x‖ ^ 2 ≤ dot x x := by
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [Prod.norm_def, max_eq_right h]
    simp only [Real.norm_eq_abs, sq_abs, dot]
    nlinarith [sq_nonneg x.1]
  · rw [Prod.norm_def, max_eq_left h]
    simp only [Real.norm_eq_abs, sq_abs, dot]
    nlinarith [sq_nonneg x.2]

theorem background_transport_pointwise (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) {p : Plane} (hp : p ∈ unitCell) :
    |dot (transport v U p) (v p)| ≤ 2 * derivativeBound U * energyDensity v p := by
  have hM := derivativeBound_nonneg U hU
  have ht : ‖transport v U p‖ ≤ derivativeBound U * ‖v p‖ :=
    (ContinuousLinearMap.le_opNorm (fderiv ℝ U p) (v p)).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_derivativeBound U hU hp) (norm_nonneg _))
  have hn : ‖v p‖ ^ 2 ≤ energyDensity v p := by
    simpa only [dot, energyDensity, pow_two] using plane_norm_sq_le_dot_self (v p)
  calc
    _ ≤ 2 * ‖transport v U p‖ * ‖v p‖ := abs_dot_le_two_norm_mul _ _
    _ ≤ 2 * derivativeBound U * ‖v p‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (show 0 ≤ (2 : ℝ) by norm_num))
        (norm_nonneg (v p))
      nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- The remaining linearized transport has an actual L2 energy bound
with a fixed, defined derivative supremum of the smooth background. -/
theorem background_transport_energy_bound (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    |(inner ℂ (physicalL2 (transport v U) (transport_contDiff hv hU)
      (transport_periodic hvp hUp)) (physicalL2 v hv hvp)).re| ≤
      2 * derivativeBound U * ‖physicalL2 v hv hvp‖ ^ 2 := by
  rw [physicalL2_inner_re]
  have hi₁ : IntegrableOn (fun p => |dot (transport v U p) (v p)|) unitCell :=
    ((dot_contDiff (transport_contDiff hv hU) hv).continuous.abs.continuousOn).integrableOn_compact
      isCompact_Icc
  have hi₂ : IntegrableOn (fun p => 2 * derivativeBound U * energyDensity v p) unitCell :=
    ((continuous_const.mul (energyDensity_contDiff hv).continuous).continuousOn).integrableOn_compact
      isCompact_Icc
  calc
    _ ≤ ∫ p in unitCell, |dot (transport v U p) (v p)| := abs_integral_le_integral_abs
    _ ≤ ∫ p in unitCell, 2 * derivativeBound U * energyDensity v p :=
      setIntegral_mono_on hi₁ hi₂ measurableSet_Icc (fun p hp =>
        background_transport_pointwise U v hU hp)
    _ = 2 * derivativeBound U * ∫ p in unitCell, energyDensity v p := integral_const_mul _ _
    _ = _ := by rw [← physicalL2_norm_sq v hv hvp]

theorem projectedMixed_inner_eq_background (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hUd : ∀ p, PhysicalStress.divergence U p = 0)
    (hvd : ∀ p, PhysicalStress.divergence v p = 0) :
    inner ℂ (projectedMixed m U v hU hv hUp hvp).1 (planarSobolev m v hv hvp).1 =
      inner ℂ (physicalL2 (transport v U) (transport_contDiff hv hU)
        (transport_periodic hvp hUp)) (physicalL2 v hv hvp) := by
  rw [projectedMixed_eq_transport_add m U v hU hv hUp hvp]
  change inner ℂ ((projectedTransport m U v hU hv hUp hvp).1 +
    (projectedTransport m v U hv hU hvp hUp).1) (planarSobolev m v hv hvp).1 = _
  rw [inner_add_left, projectedTransport_inner_zero m U v hU hv hUp hvp hUd hvd, zero_add]
  change inner ℂ (leray (physicalL2 (transport v U) (transport_contDiff hv hU)
    (transport_periodic hvp hUp))) (physicalL2 v hv hvp) = _
  rw [leray_self_adjoint, leray_ofPeriodicPlanar_of_divergence_zero v hv hvp hvd]

/-- Genuine fixed-background linearized L2 energy estimate. The coefficient
is computed from the actual smooth background derivative and is independent
of the perturbation. Every occurrence of the pairing is the actual L2 inner
product of underlying Sobolev fields, not an asserted Hm pairing estimate. -/
theorem projectedMixed_energy_bound (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hUd : ∀ p, PhysicalStress.divergence U p = 0)
    (hvd : ∀ p, PhysicalStress.divergence v p = 0) :
    |(inner ℂ (projectedMixed m U v hU hv hUp hvp).1 (planarSobolev m v hv hvp).1).re| ≤
      2 * derivativeBound U * ‖(planarSobolev m v hv hvp).1‖ ^ 2 := by
  rw [projectedMixed_inner_eq_background m U v hU hv hUp hvp hUd hvd]
  exact background_transport_energy_bound U v hU hv hUp hvp

end FlowAnalysis.PhysicalEnergy
