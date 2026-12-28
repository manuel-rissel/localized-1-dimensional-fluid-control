module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RealSmoothSobolev

@[expose] public section

/-!
# Compatible inclusions between the actual closed real Sobolev spaces

The lower-order map is the continuous extension of the identity physical
field. It is a contraction and retains precisely the same torus L2 function.
In particular it is injective, and all such inclusions compose exactly.
-/

noncomputable section

namespace FlowAnalysis.RealSobolevScale

open MeasureTheory TorusFourier TorusSobolev RealSmoothSobolev CoreTransportSobolev

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem identity_bounded {m n : ℕ} (hmn : m ≤ n) :
    boundedOnSmooth n m (LinearMap.id : SmoothField →ₗ[ℝ] SmoothField) := by
  refine ⟨1, zero_le_one, fun v => ?_⟩
  simpa only [LinearMap.id_apply, one_mul, realize_apply, CoreTransportSobolev.planarSobolev] using
    SobolevScale.norm_ofSmoothVector_mono hmn
      (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v))

def lower (m n : ℕ) (hmn : m ≤ n) : Space n →L[ℝ] Space m :=
  extendOperator n m LinearMap.id (identity_bounded hmn)

@[simp] theorem lower_ofSmooth (m n : ℕ) (hmn : m ≤ n) (v : SmoothField) :
    lower m n hmn (ofSmooth n v) = ofSmooth m v :=
  extendOperator_ofSmooth n m _ _ v

theorem lower_norm_le (m n : ℕ) (hmn : m ≤ n) (v : Space n) :
    ‖lower m n hmn v‖ ≤ ‖v‖ := by
  simpa only [lower, one_mul] using extendOperator_norm_le n m LinearMap.id
    (identity_bounded hmn) 1 (fun u => by
      simpa only [LinearMap.id_apply, one_mul, realize_apply, CoreTransportSobolev.planarSobolev] using
        SobolevScale.norm_ofSmoothVector_mono hmn
          (SobolevLens.ofPeriodicPlanar u (smooth u) (periodic u))) v

def toL2 (m : ℕ) : Space m →L[ℝ] TorusL2 :=
  ((inclusion (m : ℝ) (Nat.cast_nonneg m)).restrictScalars ℝ).comp (ambient m)

@[simp] theorem toL2_apply (m : ℕ) (v : Space m) : toL2 m v = v.val.val := rfl

@[simp] theorem toL2_ofSmooth (m : ℕ) (v : SmoothField) :
    toL2 m (ofSmooth m v) = TorusSmooth.vectorL2
      (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v)) := rfl

theorem toL2_injective (m : ℕ) : Function.Injective (toL2 m) := by
  intro u v h
  exact Subtype.ext (Subtype.ext h)

set_option synthInstance.maxHeartbeats 100000 in
/-- Regularity loss changes the normed space, never the actual represented function. -/
theorem toL2_lower (m n : ℕ) (hmn : m ≤ n) :
    (toL2 m).comp (lower m n hmn) = toL2 n := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense n).equalizer
    ((toL2 m).continuous.comp (lower m n hmn).continuous) (toL2 n).continuous
  funext v
  simp only [Function.comp_apply, lower_ofSmooth, toL2_ofSmooth]

theorem lower_injective (m n : ℕ) (hmn : m ≤ n) :
    Function.Injective (lower m n hmn) := by
  intro u v h
  apply toL2_injective n
  have hh := congrArg (toL2 m) h
  simpa only [← ContinuousLinearMap.comp_apply, toL2_lower] using hh

theorem lower_refl (m : ℕ) : lower m m le_rfl = ContinuousLinearMap.id ℝ (Space m) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense m).equalizer (lower m m le_rfl).continuous continuous_id
  funext v
  simp only [Function.comp_apply, lower_ofSmooth, id_eq]

theorem lower_comp (l m n : ℕ) (hlm : l ≤ m) (hmn : m ≤ n) :
    (lower l m hlm).comp (lower m n hmn) = lower l n (hlm.trans hmn) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense n).equalizer
    ((lower l m hlm).continuous.comp (lower m n hmn).continuous)
    (lower l n (hlm.trans hmn)).continuous
  funext v
  simp only [Function.comp_apply, lower_ofSmooth]

/-- Any two extensions of the same physical operation commute with lowering
the regularity order, whenever that operation is bounded in both orders. -/
theorem lower_extendOperator (m n r s : ℕ) (hmn : m ≤ n) (hrs : r ≤ s)
    (T : SmoothField →ₗ[ℝ] SmoothField)
    (hTlow : boundedOnSmooth m r T) (hThigh : boundedOnSmooth n s T) :
    (lower r s hrs).comp (extendOperator n s T hThigh) =
      (extendOperator m r T hTlow).comp (lower m n hmn) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense n).equalizer
    ((lower r s hrs).continuous.comp (extendOperator n s T hThigh).continuous)
    ((extendOperator m r T hTlow).continuous.comp (lower m n hmn).continuous)
  funext v
  simp only [Function.comp_apply, extendOperator_ofSmooth, lower_ofSmooth]

end FlowAnalysis.RealSobolevScale
