module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.UniformSobolevPullback
public import FlowAnalysis.MixedLinearity

@[expose] public section

/-!
# Uniform genuine Sobolev estimates for multiplication by smooth matrices

The identity transport is a genuine measure-preserving torus map. Applying
the proved same-order pullback estimate therefore gives same-order matrix
multiplication. A separate bounded linear realization of constant vectors
then controls smooth coefficient fields multiplied by finite-dimensional
time-dependent mean defects. All norms are the actual Fourier Sobolev norms.
-/

noncomputable section

namespace FlowAnalysis.SobolevMultiplication

open Set MeasureTheory Periodization LocalTorusForcing TorusFourier TorusSobolev
open CoreTransportSobolev MixedLinearity SobolevWeightedPullback

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def constantLinear (n : ℕ) : Plane →ₗ[ℝ] Sobolev (n : ℝ) where
  toFun z := planarSobolev n (fun _ => z) contDiff_const (fun _ _ => rfl)
  map_add' z w := planarSobolev_add n (fun _ => z) (fun _ => w)
    contDiff_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl)
  map_smul' c z := planarSobolev_smul n (fun _ => z) contDiff_const (fun _ _ => rfl) c

def constantCLM (n : ℕ) : Plane →L[ℝ] Sobolev (n : ℝ) :=
  LinearMap.toContinuousLinearMap (constantLinear n)

@[simp] theorem constantCLM_apply (n : ℕ) (z : Plane) :
    constantCLM n z = planarSobolev n (fun _ => z) contDiff_const (fun _ _ => rfl) := rfl

theorem constantSobolev_norm_le (n : ℕ) (z : Plane) :
    ‖planarSobolev n (fun _ => z) contDiff_const (fun _ _ => rfl)‖ ≤
      ‖constantCLM n‖ * ‖z‖ := (constantCLM n).le_opNorm z

def multiplicationData (A : ℝ → Plane → Plane →L[ℝ] Plane)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry A))
    (hp : ∀ t p k, A t (p + shift 1 k) = A t p) (t : ℝ) : Data where
  coefficient := A t
  transport := id
  coefficient_smooth := hA.comp (contDiff_const.prodMk contDiff_id)
  transport_smooth := contDiff_id
  coefficient_periodic := hp t
  transport_equivariant := fun _ _ => rfl
  quotient := ContinuousMap.id Torus
  quotient_lift := fun _ => rfl
  preserves_volume := MeasurePreserving.id volume

theorem multiplication_contDiff (A : ℝ → Plane → Plane →L[ℝ] Plane)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry A))
    (t : ℝ) (v : Plane → Plane) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => A t p (v p)) :=
  (hA.comp (contDiff_const.prodMk contDiff_id)).clm_apply hv

theorem multiplication_periodic (A : ℝ → Plane → Plane →L[ℝ] Plane)
    (hp : ∀ t p k, A t (p + shift 1 k) = A t p)
    (t : ℝ) (v : Plane → Plane) (hvp : ∀ p k, v (p + shift 1 k) = v p)
    (p : Plane) (k : Lattice) : A t (p + shift 1 k) (v (p + shift 1 k)) = A t p (v p) := by
  rw [hp, hvp]

def multiplySobolev (A : ℝ → Plane → Plane →L[ℝ] Plane)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry A))
    (hp : ∀ t p k, A t (p + shift 1 k) = A t p)
    (n : ℕ) (t : ℝ) (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvp : ∀ p k, v (p + shift 1 k) = v p) :
    Sobolev (n : ℝ) :=
  planarSobolev n (fun p => A t p (v p)) (multiplication_contDiff A hA t v hv)
    (multiplication_periodic A hp t v hvp)

/-- The constant depends only on the coefficient, time set, and order;
it is chosen before the field being multiplied. -/
theorem exists_uniform_multiplication_bound (A : ℝ → Plane → Plane →L[ℝ] Plane)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry A))
    (hp : ∀ t p k, A t (p + shift 1 k) = A t p)
    (S : Set ℝ) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ (v : Plane → Plane)
      (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvp : ∀ p k, v (p + shift 1 k) = v p),
      ‖multiplySobolev A hA hp n t v hv hvp‖ ≤ C * ‖planarSobolev n v hv hvp‖ := by
  obtain ⟨C, hC, hb⟩ := UniformSobolevPullback.exists_uniform_norm_bound
    (multiplicationData A hA hp) hA contDiff_snd S hS n
  exact ⟨C, hC, hb⟩

def coefficientSobolev (A : ℝ → Plane → Plane →L[ℝ] Plane)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry A))
    (hp : ∀ t p k, A t (p + shift 1 k) = A t p)
    (n : ℕ) (t : ℝ) (z : Plane) : Sobolev (n : ℝ) :=
  multiplySobolev A hA hp n t (fun _ => z) contDiff_const (fun _ _ => rfl)

/-- Uniform H^n control of a fixed coefficient times an arbitrary vector. -/
theorem exists_uniform_coefficient_bound (A : ℝ → Plane → Plane →L[ℝ] Plane)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry A))
    (hp : ∀ t p k, A t (p + shift 1 k) = A t p)
    (S : Set ℝ) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ z : Plane,
      ‖coefficientSobolev A hA hp n t z‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_multiplication_bound A hA hp S hS n
  refine ⟨C * ‖constantCLM n‖, mul_nonneg hC (norm_nonneg _), ?_⟩
  intro t ht z
  exact (hb t ht (fun _ => z) contDiff_const (fun _ _ => rfl)).trans
    (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (constantSobolev_norm_le n z) hC)

end FlowAnalysis.SobolevMultiplication
