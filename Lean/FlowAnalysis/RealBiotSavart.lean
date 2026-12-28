module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealVorticity
public import FlowAnalysis.RealSobolevScale

@[expose] public section

/-!
# Biot--Savart on the complete real Sobolev spaces

The operator is extended from its independently constructed real physical
formula. Its ambient realization is exactly the actual Fourier multiplier,
and its one-order gain and its bound survive completion. Compatibility
between regularity levels is proved by uniqueness on the dense smooth domain.
-/

noncomputable section

namespace FlowAnalysis.RealBiotSavart

open TorusSobolev RealSmoothSobolev RealVorticity SmoothVorticity RealSobolevScale

/-- The actual smooth real periodic inverse-curl velocity. -/
def field (v : SmoothField) : SmoothField :=
  ⟨physicalBiot v (smooth v) (periodic v),
    physicalBiot_contDiff v (smooth v) (periodic v),
    physicalBiot_periodic v (smooth v) (periodic v)⟩

theorem realize_field (m : ℕ) (v : SmoothField) :
    realize (m + 1) (field v) = (biotNat m).restrictScalars ℝ (realize m v) :=
  (physicalBiot_planarSobolev m v (smooth v) (periodic v)).symm

/-- Linearity is checked against the genuine injective Sobolev realization. -/
def smoothOperator : SmoothField →ₗ[ℝ] SmoothField where
  toFun := field
  map_add' u v := by
    apply realize_injective 1
    change realize (0 + 1) (field (u + v)) = realize (0 + 1) (field u + field v)
    rw [map_add, realize_field, realize_field, realize_field, map_add, map_add]
  map_smul' c v := by
    apply realize_injective 1
    change realize (0 + 1) (field (c • v)) = realize (0 + 1) (c • field v)
    rw [map_smul, realize_field, realize_field, map_smul, map_smul]

theorem smoothOperator_norm_le (m : ℕ) (v : SmoothField) :
    ‖realize (m + 1) (smoothOperator v)‖ ≤ 2 * ‖realize m v‖ := by
  change ‖realize (m + 1) (field v)‖ ≤ _
  rw [realize_field]
  exact biotNat_norm_le m _

theorem smoothOperator_bounded (m : ℕ) : boundedOnSmooth m (m + 1) smoothOperator :=
  ⟨2, by norm_num, smoothOperator_norm_le m⟩

/-- The actual one-order smoothing operator on the complete real spaces. -/
def biot (m : ℕ) : Space m →L[ℝ] Space (m + 1) :=
  extendOperator m (m + 1) smoothOperator (smoothOperator_bounded m)

@[simp] theorem biot_ofSmooth (m : ℕ) (v : SmoothField) :
    biot m (ofSmooth m v) = ofSmooth (m + 1) (smoothOperator v) :=
  extendOperator_ofSmooth m (m + 1) smoothOperator (smoothOperator_bounded m) v

theorem biot_norm_le (m : ℕ) (w : Space m) : ‖biot m w‖ ≤ 2 * ‖w‖ :=
  extendOperator_norm_le m (m + 1) smoothOperator (smoothOperator_bounded m)
    2 (smoothOperator_norm_le m) w

theorem biot_opNorm_le (m : ℕ) : ‖biot m‖ ≤ 2 :=
  extendOperator_opNorm_le m (m + 1) smoothOperator (smoothOperator_bounded m)
    2 (by norm_num) (smoothOperator_norm_le m)

/-- The completed real operation has exactly the established ambient Fourier
symbol. No alternative inverse is selected during completion. -/
theorem ambient_biot (m : ℕ) :
    (ambient (m + 1)).comp (biot m) =
      ((biotNat m).restrictScalars ℝ).comp (ambient m) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense m).equalizer
    ((ambient (m + 1)).continuous.comp (biot m).continuous)
    (((biotNat m).restrictScalars ℝ).continuous.comp (ambient m).continuous)
  funext v
  simp only [Function.comp_apply, biot_ofSmooth, ambient_ofSmooth]
  exact realize_field m v

theorem ambient_biot_apply (m : ℕ) (w : Space m) :
    ambient (m + 1) (biot m w) = biotNat m (ambient m w) := by
  have h := congrArg (fun T : Space m →L[ℝ] Sobolev ((m + 1 : ℕ) : ℝ) => T w)
    (ambient_biot m)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars'] using h

/-- Changing the Sobolev regularity does not change the represented velocity. -/
theorem biot_lower (m n : ℕ) (hmn : m ≤ n) :
    (lower (m + 1) (n + 1) (Nat.add_le_add_right hmn 1)).comp (biot n) =
      (biot m).comp (lower m n hmn) :=
  lower_extendOperator m n (m + 1) (n + 1) hmn (Nat.add_le_add_right hmn 1)
    smoothOperator (smoothOperator_bounded m) (smoothOperator_bounded n)

/-- The same physical operation viewed on a fixed regularity level. -/
def sameOrder (m : ℕ) : Space m →L[ℝ] Space m :=
  (lower m (m + 1) (Nat.le_succ m)).comp (biot m)

@[simp] theorem sameOrder_ofSmooth (m : ℕ) (v : SmoothField) :
    sameOrder m (ofSmooth m v) = ofSmooth m (smoothOperator v) := by
  rw [sameOrder, ContinuousLinearMap.comp_apply, biot_ofSmooth, lower_ofSmooth]

theorem sameOrder_norm_le (m : ℕ) (w : Space m) : ‖sameOrder m w‖ ≤ 2 * ‖w‖ :=
  (lower_norm_le m (m + 1) (Nat.le_succ m) (biot m w)).trans (biot_norm_le m w)

theorem sameOrder_opNorm_le (m : ℕ) : ‖sameOrder m‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (sameOrder_norm_le m)

end FlowAnalysis.RealBiotSavart
