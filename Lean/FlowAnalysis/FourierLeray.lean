module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic

@[expose] public section

/-!
# The concrete full-mean Fourier Leray multiplier

The frequency set is `Fin 2 → ℤ`; the coefficient space is the actual complex
Euclidean space `EuclideanSpace ℂ (Fin 2)`.  The frequencywise Leray multiplier
is constructed as an orthogonal projection, and its explicit Fourier formula
is proved.  In particular its zero-frequency multiplier is the identity.

The final section constructs the pointwise multiplier on Mathlib's genuine
normed `lp` space with exponent two.  These are coefficient-space theorems:
no identification with functions on the torus, Fourier transform theorem,
Sobolev regularity theorem, or Navier--Stokes solution theorem is asserted here.
-/

noncomputable section

namespace FlowAnalysis
namespace FourierLeray

abbrev Frequency := Fin 2 → ℤ
abbrev Coefficient := EuclideanSpace ℂ (Fin 2)

/-- The integer frequency embedded as a vector in complex Euclidean space. -/
def frequencyVector (k : Frequency) : Coefficient :=
  WithLp.toLp 2 (fun i => (k i : ℂ))

@[simp] theorem frequencyVector_apply (k : Frequency) (i : Fin 2) :
    frequencyVector k i = (k i : ℂ) := rfl

@[simp] theorem frequencyVector_zero : frequencyVector 0 = 0 := by
  ext i
  simp [frequencyVector]

/-- The longitudinal line at a frequency; at zero it is the zero subspace. -/
def longitudinal (k : Frequency) : Submodule ℂ Coefficient :=
  ℂ ∙ frequencyVector k

/-- Complex Fourier coefficients satisfying the frequency divergence constraint. -/
def solenoidal (k : Frequency) : Submodule ℂ Coefficient :=
  (longitudinal k)ᗮ

/-- The actual full-mean Leray multiplier at a frequency. -/
def multiplier (k : Frequency) : Coefficient →L[ℂ] Coefficient :=
  (solenoidal k).starProjection

/-- The scalar symbol of divergence with its harmless factor `I` omitted. -/
def frequencyDivergence (k : Frequency) (v : Coefficient) : ℂ :=
  ∑ i : Fin 2, (k i : ℂ) * v i

theorem inner_frequencyVector (k : Frequency) (v : Coefficient) :
    inner ℂ (frequencyVector k) v = frequencyDivergence k v := by
  simp [frequencyDivergence, PiLp.inner_apply, mul_comm]

/-- The squared Euclidean length of the integer frequency. -/
def squaredFrequency (k : Frequency) : ℝ := ∑ i : Fin 2, (k i : ℝ) ^ 2

theorem frequencyVector_norm_sq (k : Frequency) :
    ‖frequencyVector k‖ ^ 2 = squaredFrequency k := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [squaredFrequency, sq_abs]

theorem frequencyVector_eq_zero_iff (k : Frequency) :
    frequencyVector k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext i
    have hi := congrArg (fun v : Coefficient => v i) h
    simpa using hi
  · rintro rfl
    exact frequencyVector_zero

theorem squaredFrequency_pos (k : Frequency) (hk : k ≠ 0) :
    0 < squaredFrequency k := by
  rw [← frequencyVector_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hk ((frequencyVector_eq_zero_iff k).mp h)))

theorem squaredFrequency_coordinates (k : Frequency) :
    squaredFrequency k = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
  simp [squaredFrequency, Fin.sum_univ_two]

theorem mem_solenoidal_iff (k : Frequency) (v : Coefficient) :
    v ∈ solenoidal k ↔ frequencyDivergence k v = 0 := by
  rw [solenoidal, longitudinal,
    Submodule.mem_orthogonal_singleton_iff_inner_right, inner_frequencyVector]

/-- The projection formula is valid even at zero, using the usual totalized
division convention; the separate zero-frequency theorem states its meaning. -/
theorem multiplier_formula (k : Frequency) (v : Coefficient) :
    multiplier k v = v -
      (frequencyDivergence k v / ((‖frequencyVector k‖ ^ 2 : ℝ) : ℂ)) •
        frequencyVector k := by
  change (ℂ ∙ frequencyVector k)ᗮ.starProjection v = _
  rw [Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, inner_frequencyVector]
  rfl

/-- The usual Fourier formula, with the denominator explicitly equal to `|k|²`.
It remains valid at zero, and its denominator is positive at nonzero frequency. -/
theorem multiplier_fourier_formula (k : Frequency) (v : Coefficient) :
    multiplier k v = v -
      (frequencyDivergence k v / (squaredFrequency k : ℂ)) • frequencyVector k := by
  rw [multiplier_formula, frequencyVector_norm_sq]

theorem multiplier_coordinate_formula (k : Frequency) (v : Coefficient) (i : Fin 2) :
    multiplier k v i = v i -
      (frequencyDivergence k v / (squaredFrequency k : ℂ)) * (k i : ℂ) := by
  rw [multiplier_fourier_formula]
  rfl

/-- Every output coefficient satisfies the divergence constraint. -/
theorem multiplier_divergence (k : Frequency) (v : Coefficient) :
    frequencyDivergence k (multiplier k v) = 0 := by
  apply (mem_solenoidal_iff k _).mp
  exact Submodule.starProjection_apply_mem _ _

/-- Exactly the divergence-free coefficients are fixed by this multiplier. -/
theorem multiplier_eq_self_iff (k : Frequency) (v : Coefficient) :
    multiplier k v = v ↔ frequencyDivergence k v = 0 := by
  rw [multiplier, Submodule.starProjection_eq_self_iff, mem_solenoidal_iff]

theorem multiplier_idempotent (k : Frequency) (v : Coefficient) :
    multiplier k (multiplier k v) = multiplier k v :=
  (multiplier_eq_self_iff _ _).mpr (multiplier_divergence _ _)

/-- The full-mean projection keeps the constant coefficient. -/
@[simp] theorem multiplier_zero_frequency (v : Coefficient) :
    multiplier 0 v = v := by
  apply (multiplier_eq_self_iff _ _).mpr
  simp [frequencyDivergence]

/-- There is no amplification of the Euclidean coefficient norm. -/
theorem multiplier_norm_le (k : Frequency) (v : Coefficient) :
    ‖multiplier k v‖ ≤ ‖v‖ :=
  Submodule.norm_starProjection_apply_le _ v

/-- The concrete multiplier is self-adjoint for the complex inner product. -/
theorem multiplier_self_adjoint (k : Frequency) (u v : Coefficient) :
    inner ℂ (multiplier k u) v = inner ℂ u (multiplier k v) :=
  Submodule.inner_starProjection_left_eq_right _ _ _

/-- The longitudinal coefficient is killed, including the degenerate zero case. -/
theorem multiplier_frequencyVector (k : Frequency) :
    multiplier k (frequencyVector k) = 0 := by
  exact Submodule.starProjection_orthogonalComplement_singleton_eq_zero _

/-- The kernel consists exactly of the longitudinal line, which is zero at `k=0`. -/
theorem multiplier_eq_zero_iff (k : Frequency) (v : Coefficient) :
    multiplier k v = 0 ↔ v ∈ longitudinal k := by
  change v ∈ LinearMap.ker (solenoidal k).starProjection.toLinearMap ↔ _
  rw [Submodule.ker_starProjection, solenoidal, Submodule.orthogonal_orthogonal]

theorem multiplier_opNorm_le (k : Frequency) : ‖multiplier k‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

/-- Genuine square-summable coefficient sequences, with Mathlib's `lp` norm. -/
abbrev FourierL2 := lp (fun _ : Frequency => Coefficient) 2

private theorem exponent_two_pos : 0 < (2 : ENNReal).toReal := by norm_num

/-- Domination of each coefficient proves preservation of square summability. -/
theorem multiplier_memℓp (u : FourierL2) :
    Memℓp (fun k => multiplier k (u k)) (2 : ENNReal) := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((lp.memℓp u).summable exponent_two_pos)
  · positivity
  · exact Real.rpow_le_rpow (norm_nonneg _) (multiplier_norm_le _ _)
      exponent_two_pos.le

/-- The pointwise Leray operation, as a genuine element of `lp`. -/
def projectL2 (u : FourierL2) : FourierL2 :=
  ⟨fun k => multiplier k (u k), multiplier_memℓp u⟩

@[simp] theorem projectL2_apply (u : FourierL2) (k : Frequency) :
    projectL2 u k = multiplier k (u k) := rfl

/-- Summing the frequencywise norm estimates gives the actual `lp` norm bound. -/
theorem projectL2_norm_le (u : FourierL2) : ‖projectL2 u‖ ≤ ‖u‖ := by
  apply lp.norm_le_of_forall_sum_le exponent_two_pos (norm_nonneg _)
  intro s
  calc
    ∑ k ∈ s, ‖projectL2 u k‖ ^ (2 : ENNReal).toReal
        ≤ ∑ k ∈ s, ‖u k‖ ^ (2 : ENNReal).toReal := by
          apply Finset.sum_le_sum
          intro k hk
          exact Real.rpow_le_rpow (norm_nonneg _) (multiplier_norm_le _ _)
            exponent_two_pos.le
    _ ≤ ‖u‖ ^ (2 : ENNReal).toReal :=
      lp.sum_rpow_le_norm_rpow exponent_two_pos u s

/-- The concrete infinite-frequency Leray projection as a bounded linear map. -/
def lerayL2 : FourierL2 →L[ℂ] FourierL2 :=
  LinearMap.mkContinuous
    { toFun := projectL2
      map_add' := by
        intro u v
        apply lp.ext
        funext k
        exact (multiplier k).map_add _ _
      map_smul' := by
        intro c u
        apply lp.ext
        funext k
        exact (multiplier k).map_smul c _ }
    1 (by
      intro u
      change ‖projectL2 u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using projectL2_norm_le u)

@[simp] theorem lerayL2_apply (u : FourierL2) (k : Frequency) :
    lerayL2 u k = multiplier k (u k) := rfl

theorem lerayL2_norm_le (u : FourierL2) : ‖lerayL2 u‖ ≤ ‖u‖ :=
  projectL2_norm_le u

theorem lerayL2_divergence (u : FourierL2) (k : Frequency) :
    frequencyDivergence k (lerayL2 u k) = 0 :=
  multiplier_divergence _ _

theorem lerayL2_eq_self_iff (u : FourierL2) :
    lerayL2 u = u ↔ ∀ k, frequencyDivergence k (u k) = 0 := by
  constructor
  · intro h k
    rw [← h]
    exact lerayL2_divergence _ _
  · intro h
    apply lp.ext
    funext k
    exact (multiplier_eq_self_iff k (u k)).mpr (h k)

theorem lerayL2_idempotent (u : FourierL2) :
    lerayL2 (lerayL2 u) = lerayL2 u :=
  (lerayL2_eq_self_iff _).mpr (lerayL2_divergence _)

/-- The mean is exactly preserved in the constructed square-summable model. -/
@[simp] theorem lerayL2_preserves_zero_frequency (u : FourierL2) :
    lerayL2 u 0 = u 0 := multiplier_zero_frequency _

/-- The global operator is self-adjoint for the genuine Hilbert-space product. -/
theorem lerayL2_self_adjoint (u v : FourierL2) :
    inner ℂ (lerayL2 u) v = inner ℂ u (lerayL2 v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  exact multiplier_self_adjoint k (u k) (v k)

theorem lerayL2_opNorm_le : ‖lerayL2‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound lerayL2 (by norm_num)
  intro u
  simpa only [one_mul] using lerayL2_norm_le u

theorem lerayL2_residual_orthogonal (u v : FourierL2) :
    inner ℂ (u - lerayL2 u) (lerayL2 v) = 0 := by
  rw [inner_sub_left, lerayL2_self_adjoint, lerayL2_idempotent, sub_self]

/-- Orthogonality gives the exact Pythagorean energy decomposition. -/
theorem lerayL2_pythagoras (u : FourierL2) :
    ‖u‖ ^ 2 = ‖u - lerayL2 u‖ ^ 2 + ‖lerayL2 u‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (u - lerayL2 u) (lerayL2 u) (lerayL2_residual_orthogonal u u)
  simpa only [sub_add_cancel, pow_two] using h

theorem lerayL2_eq_zero_iff (u : FourierL2) :
    lerayL2 u = 0 ↔ ∀ k, u k ∈ longitudinal k := by
  constructor
  · intro h k
    apply (multiplier_eq_zero_iff k (u k)).mp
    have hk := congrArg (fun v : FourierL2 => v k) h
    exact hk
  · intro h
    apply lp.ext
    funext k
    exact (multiplier_eq_zero_iff k (u k)).mpr (h k)

theorem lerayL2_range :
    Set.range lerayL2 = {u : FourierL2 | ∀ k, frequencyDivergence k (u k) = 0} := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact lerayL2_divergence v
  · intro h
    exact ⟨u, (lerayL2_eq_self_iff u).mpr h⟩

/-- The solenoidal coefficient space is a closed subspace of the actual `lp` topology. -/
theorem solenoidalL2_isClosed :
    IsClosed {u : FourierL2 | ∀ k, frequencyDivergence k (u k) = 0} := by
  have hset : {u : FourierL2 | ∀ k, frequencyDivergence k (u k) = 0} =
      {u : FourierL2 | lerayL2 u = u} := by
    ext u
    exact (lerayL2_eq_self_iff u).symm
  rw [hset]
  exact isClosed_eq lerayL2.continuous continuous_id

/-- A sequence supported at frequency zero is fixed pointwise. -/
theorem lerayL2_constant_sequence (v : Coefficient) :
    lerayL2 (lp.single 2 (0 : Frequency) v) = lp.single 2 0 v := by
  apply (lerayL2_eq_self_iff _).mpr
  intro k
  by_cases hk : k = 0
  · subst k
    simp [frequencyDivergence]
  · rw [lp.single_apply_ne (E := fun _ : Frequency => Coefficient) 2 0 v hk]
    simp [frequencyDivergence]

/-! ## Weighted coefficient estimates

The following statements use the standard positive Fourier weights and the
actual `lp` norm of the weighted coefficients.  They do not assert a Fourier
identification with any function-space definition of a torus Sobolev space.
-/

/-- The usual real Sobolev weight; squaring it gives `(1 + |k|²)^s`. -/
def sobolevWeight (s : ℝ) (k : Frequency) : ℝ :=
  (1 + squaredFrequency k) ^ (s / 2)

theorem sobolevWeight_pos (s : ℝ) (k : Frequency) : 0 < sobolevWeight s k := by
  apply Real.rpow_pos_of_pos
  rw [← frequencyVector_norm_sq]
  positivity

/-- Reweight coefficients as a genuine `lp` element, with summability required. -/
def weightedCoefficients (s : ℝ) (u : Frequency → Coefficient)
    (hu : Memℓp (fun k => (sobolevWeight s k : ℂ) • u k) (2 : ENNReal)) : FourierL2 :=
  ⟨fun k => (sobolevWeight s k : ℂ) • u k, hu⟩

theorem multiplier_commutes_weight (s : ℝ) (k : Frequency) (v : Coefficient) :
    multiplier k ((sobolevWeight s k : ℂ) • v) =
      (sobolevWeight s k : ℂ) • multiplier k v :=
  (multiplier k).map_smul _ _

/-- The concrete Leray multiplier preserves every standard weighted `ℓ²` class. -/
theorem weighted_multiplier_memℓp (s : ℝ) (u : Frequency → Coefficient)
    (hu : Memℓp (fun k => (sobolevWeight s k : ℂ) • u k) (2 : ENNReal)) :
    Memℓp (fun k => (sobolevWeight s k : ℂ) • multiplier k (u k)) (2 : ENNReal) := by
  have h := multiplier_memℓp (weightedCoefficients s u hu)
  simpa only [weightedCoefficients, multiplier_commutes_weight] using h

/-- The weighted projection is exactly the genuine `ℓ²` projection of the
weighted coefficients, so no formal sum is substituted for an analytic norm. -/
theorem weighted_projection_eq (s : ℝ) (u : Frequency → Coefficient)
    (hu : Memℓp (fun k => (sobolevWeight s k : ℂ) • u k) (2 : ENNReal)) :
    weightedCoefficients s (fun k => multiplier k (u k))
        (weighted_multiplier_memℓp s u hu) =
      lerayL2 (weightedCoefficients s u hu) := by
  apply lp.ext
  funext k
  exact (multiplier_commutes_weight s k (u k)).symm

/-- Contraction in every weighted coefficient norm, for all real orders `s`. -/
theorem weighted_projection_norm_le (s : ℝ) (u : Frequency → Coefficient)
    (hu : Memℓp (fun k => (sobolevWeight s k : ℂ) • u k) (2 : ENNReal)) :
    ‖weightedCoefficients s (fun k => multiplier k (u k))
        (weighted_multiplier_memℓp s u hu)‖ ≤ ‖weightedCoefficients s u hu‖ := by
  rw [weighted_projection_eq]
  exact lerayL2_norm_le _

/-! ## The order-one symbol of projected tensor divergence

Tensor rows are complex Euclidean vectors, and their outer `PiLp 2` norm is
the Frobenius norm.  The factor `I` is the derivative multiplier for the
torus of period `2 * π`.  Only coefficient symbols and weighted
sequence norms are used; no distributional Fourier differentiation theorem
is silently assumed.
-/

abbrev TensorCoefficient := PiLp 2 (fun _ : Fin 2 => Coefficient)
abbrev TensorFourierL2 := lp (fun _ : Frequency => TensorCoefficient) 2

/-- The coefficient symbol `(div A)_i = I * ∑_j k_j A_{ij}`. -/
def tensorDivergence (k : Frequency) (A : TensorCoefficient) : Coefficient :=
  WithLp.toLp 2 (fun i => Complex.I * frequencyDivergence k (A i))

@[simp] theorem tensorDivergence_apply (k : Frequency) (A : TensorCoefficient) (i : Fin 2) :
    tensorDivergence k A i = Complex.I * frequencyDivergence k (A i) := rfl

/-- Rowwise complex Cauchy--Schwarz gives the sharp order-one symbol estimate. -/
theorem tensorDivergence_norm_sq_le (k : Frequency) (A : TensorCoefficient) :
    ‖tensorDivergence k A‖ ^ 2 ≤ ‖frequencyVector k‖ ^ 2 * ‖A‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq (tensorDivergence k A),
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => Coefficient) A]
  calc
    ∑ i : Fin 2, ‖tensorDivergence k A i‖ ^ 2
        ≤ ∑ i : Fin 2, (‖frequencyVector k‖ * ‖A i‖) ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [tensorDivergence_apply, norm_mul, Complex.norm_I, one_mul]
          rw [← inner_frequencyVector]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_inner_le_norm (𝕜 := ℂ) _ _) 2
    _ = ‖frequencyVector k‖ ^ 2 * ∑ i : Fin 2, ‖A i‖ ^ 2 := by
      simp_rw [mul_pow]
      exact (Finset.mul_sum _ _ _).symm

theorem tensorDivergence_norm_le (k : Frequency) (A : TensorCoefficient) :
    ‖tensorDivergence k A‖ ≤ ‖frequencyVector k‖ * ‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simpa only [mul_pow] using tensorDivergence_norm_sq_le k A

/-- The concrete Leray projection of the tensor-divergence symbol. -/
def projectedTensorDivergence (k : Frequency) (A : TensorCoefficient) : Coefficient :=
  multiplier k (tensorDivergence k A)

theorem projectedTensorDivergence_norm_le (k : Frequency) (A : TensorCoefficient) :
    ‖projectedTensorDivergence k A‖ ≤ ‖frequencyVector k‖ * ‖A‖ :=
  (multiplier_norm_le k _).trans (tensorDivergence_norm_le k A)

theorem projectedTensorDivergence_order_one (k : Frequency) (A : TensorCoefficient) :
    ‖projectedTensorDivergence k A‖ ≤ Real.sqrt (1 + squaredFrequency k) * ‖A‖ := by
  apply (projectedTensorDivergence_norm_le k A).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← frequencyVector_norm_sq]
  have h : ‖frequencyVector k‖ ^ 2 ≤ 1 + ‖frequencyVector k‖ ^ 2 := by linarith
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h

theorem sobolevWeight_shift (s : ℝ) (k : Frequency) :
    sobolevWeight (s - 1) k * Real.sqrt (1 + squaredFrequency k) = sobolevWeight s k := by
  have hk : 0 < 1 + squaredFrequency k := by
    rw [← frequencyVector_norm_sq]
    positivity
  rw [sobolevWeight, sobolevWeight, Real.sqrt_eq_rpow, ← Real.rpow_add hk]
  congr 1
  ring

/-- The scalar weights convert the order-one estimate into a one-derivative
loss with constant one, for every real order. -/
theorem weighted_projectedTensorDivergence_pointwise (s : ℝ) (k : Frequency)
    (A : TensorCoefficient) :
    ‖(sobolevWeight (s - 1) k : ℂ) • projectedTensorDivergence k A‖ ≤
      ‖(sobolevWeight s k : ℂ) • A‖ := by
  simp only [norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_pos (s - 1) k).le,
    Real.norm_of_nonneg (sobolevWeight_pos s k).le]
  calc
    sobolevWeight (s - 1) k * ‖projectedTensorDivergence k A‖
        ≤ sobolevWeight (s - 1) k *
            (Real.sqrt (1 + squaredFrequency k) * ‖A‖) :=
          mul_le_mul_of_nonneg_left (projectedTensorDivergence_order_one k A)
            (sobolevWeight_pos (s - 1) k).le
    _ = sobolevWeight s k * ‖A‖ := by rw [← mul_assoc, sobolevWeight_shift]

/-- A weighted tensor sequence as an actual square-summable element. -/
def weightedTensorCoefficients (s : ℝ) (A : Frequency → TensorCoefficient)
    (hA : Memℓp (fun k => (sobolevWeight s k : ℂ) • A k) (2 : ENNReal)) :
    TensorFourierL2 := ⟨fun k => (sobolevWeight s k : ℂ) • A k, hA⟩

theorem weighted_projectedTensorDivergence_memℓp (s : ℝ) (A : Frequency → TensorCoefficient)
    (hA : Memℓp (fun k => (sobolevWeight s k : ℂ) • A k) (2 : ENNReal)) :
    Memℓp (fun k => (sobolevWeight (s - 1) k : ℂ) •
      projectedTensorDivergence k (A k)) (2 : ENNReal) := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (hA.summable exponent_two_pos)
  · positivity
  · exact Real.rpow_le_rpow (norm_nonneg _)
      (weighted_projectedTensorDivergence_pointwise s k (A k)) exponent_two_pos.le

/-- The genuine weighted `ℓ²` estimate for `P div`: order `s` tensors map to
order `s - 1` vector coefficients.  All infinite sums converge by construction. -/
theorem weighted_projectedTensorDivergence_norm_le (s : ℝ) (A : Frequency → TensorCoefficient)
    (hA : Memℓp (fun k => (sobolevWeight s k : ℂ) • A k) (2 : ENNReal)) :
    ‖weightedCoefficients (s - 1) (fun k => projectedTensorDivergence k (A k))
        (weighted_projectedTensorDivergence_memℓp s A hA)‖ ≤
      ‖weightedTensorCoefficients s A hA‖ := by
  apply lp.norm_le_of_forall_sum_le exponent_two_pos (norm_nonneg _)
  intro t
  apply le_trans (Finset.sum_le_sum (fun k hk => ?_))
    (lp.sum_rpow_le_norm_rpow exponent_two_pos (weightedTensorCoefficients s A hA) t)
  exact Real.rpow_le_rpow (norm_nonneg _)
    (weighted_projectedTensorDivergence_pointwise s k (A k)) exponent_two_pos.le

end FourierLeray
end FlowAnalysis
