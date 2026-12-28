module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearizedVorticity
public import FlowAnalysis.RealSmoothSobolev
public import FlowAnalysis.SobolevMultiplication
public import FlowAnalysis.PhysicalMeanDerivative

@[expose] public section

/-!
# The actual bounded vorticity-coupling operator

For a fixed smooth periodic background U, this module constructs the real
linear operator sending a velocity v to the scalar-encoded field
((v dot grad curl U), 0).  The spatial matrix is the actual derivative of
the background curl followed by scalar embedding.  The already proved
same-order multiplication estimate supplies an actual Fourier Sobolev
bound, and density gives the unique bounded extension to the closed real
Sobolev spaces.

There is no assumption that a first-order transport operator is bounded
on H^m.  Only the zeroth-order coupling in v is extended here.
-/

noncomputable section

namespace FlowAnalysis.LinearizedVorticityCoupling

open Set Periodization GlobalVectorCalculus LinearizedVorticity
open RealSmoothSobolev SobolevMultiplication CoreTransportSobolev

abbrev Plane := ℝ × ℝ

/-- The scalar component is embedded as the first vector component. -/
def scalarEmbedding : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0

@[simp] theorem scalarEmbedding_apply (r : ℝ) : scalarEmbedding r = (r, 0) := rfl

/-- The actual spatial matrix multiplying the perturbation velocity. -/
def coefficient (U : SmoothField) (x : Plane) : Plane →L[ℝ] Plane :=
  scalarEmbedding.comp (fderiv ℝ (planarCurl (U : Plane → Plane)) x)

theorem coefficient_contDiff (U : SmoothField) :
    ContDiff ℝ (⊤ : ℕ∞) (coefficient U) :=
  contDiff_const.clm_comp ((planarCurl_contDiff (smooth U)).fderiv_right (by simp))

theorem coefficient_periodic (U : SmoothField) (x : Plane) (n : Lattice) :
    coefficient U (x + shift 1 n) = coefficient U x := by
  unfold coefficient
  congr 1
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext fun y => planarCurl_periodic (periodic U) y n

@[simp] theorem coefficient_apply (U : SmoothField) (x v : Plane) :
    coefficient U x v = (fderiv ℝ (planarCurl (U : Plane → Plane)) x v, 0) := rfl

def smoothOperator (U : SmoothField) : SmoothField →ₗ[ℝ] SmoothField where
  toFun v := ⟨fun x => coefficient U x ((v : Plane → Plane) x),
    (coefficient_contDiff U).clm_apply (smooth v),
    fun x n => by dsimp only; rw [coefficient_periodic, periodic v]⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact (coefficient U x).map_add ((u : Plane → Plane) x) ((v : Plane → Plane) x)
  map_smul' c v := by
    apply Subtype.ext
    funext x
    exact (coefficient U x).map_smul c ((v : Plane → Plane) x)

/-- This independently defined coefficient has exactly the Euler coupling. -/
theorem smoothOperator_apply (U v : SmoothField) (x : Plane) :
    (smoothOperator U v : Plane → Plane) x =
      (scalarTransport (v : Plane → Plane) (planarCurl (U : Plane → Plane)) x, 0) := rfl

theorem constantCoefficient_joint_contDiff (U : SmoothField) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun _ : ℝ => coefficient U)) :=
  (coefficient_contDiff U).comp contDiff_snd

/-- One constant works for all smooth inputs in the actual same-order norm. -/
theorem smoothOperator_bounded (U : SmoothField) (m : ℕ) :
    boundedOnSmooth m m (smoothOperator U) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_multiplication_bound
    (fun _ : ℝ => coefficient U) (constantCoefficient_joint_contDiff U)
    (fun _ => coefficient_periodic U) {0} isCompact_singleton m
  refine ⟨C, hC, ?_⟩
  intro v
  exact hb 0 (by simp) (v : Plane → Plane) (smooth v) (periodic v)

/-- The actual coupling CLM on the closed real subspace of Fourier H^m. -/
def operator (U : SmoothField) (m : ℕ) : Space m →L[ℝ] Space m :=
  extendOperator m m (smoothOperator U) (smoothOperator_bounded U m)

@[simp] theorem operator_ofSmooth (U v : SmoothField) (m : ℕ) :
    operator U m (ofSmooth m v) = ofSmooth m (smoothOperator U v) :=
  extendOperator_ofSmooth m m _ _ v

theorem operator_ambient_ofSmooth (U v : SmoothField) (m : ℕ) :
    ambient m (operator U m (ofSmooth m v)) = realize m (smoothOperator U v) := by
  rw [operator_ofSmooth, ambient_ofSmooth]

theorem operator_norm_bound (U : SmoothField) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Space m, ‖operator U m v‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hb⟩ := smoothOperator_bounded U m
  exact ⟨C, hC, extendOperator_norm_le m m _ _ C hb⟩

/-- Any other continuous extension of this physical operation is identical. -/
theorem operator_unique (U : SmoothField) (m : ℕ) (S : Space m →L[ℝ] Space m)
    (hS : ∀ v, S (ofSmooth m v) = ofSmooth m (smoothOperator U v)) : operator U m = S :=
  extendOperator_unique m m _ _ S hS

/-- The actual scalar coupling has zero physical mean for every solenoidal
velocity input, by periodic integration by parts. -/
theorem smoothOperator_mean_zero (U v : SmoothField)
    (hdiv : ∀ x, PhysicalStress.divergence (v : Plane → Plane) x = 0) :
    PhysicalMean.physicalMean (smoothOperator U v : Plane → Plane) = 0 := by
  apply Prod.ext
  · rw [PhysicalMean.physicalMean_fst _ (smooth (smoothOperator U v)).continuous]
    change (∫ x in cell 1, scalarTransport (v : Plane → Plane)
      (planarCurl (U : Plane → Plane)) x) = 0
    exact PhysicalMeanDerivative.scalar_transport_integral_zero
      (v : Plane → Plane) (planarCurl (U : Plane → Plane))
      (smooth v) (planarCurl_contDiff (smooth U)) (periodic v)
      (planarCurl_periodic (periodic U)) hdiv
  · rw [PhysicalMean.physicalMean_snd _ (smooth (smoothOperator U v)).continuous]
    change (∫ _x in cell 1, (0 : ℝ)) = 0
    simp

end FlowAnalysis.LinearizedVorticityCoupling
