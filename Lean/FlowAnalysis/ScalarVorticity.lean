module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.VorticityInvariants

@[expose] public section

/-!
# The actual scalar subspace and its invariance under flow pullback

Projection onto the first component is constructed as an actual bounded
Fourier multiplier and as the continuous extension of the physical map
`(v₁,v₂) ↦ (v₁,0)`. Its fixed space is exactly the kernel of the actual second
L² component. It commutes with the already constructed flow pullback.
-/

noncomputable section

namespace FlowAnalysis.ScalarVorticity

open Set MeasureTheory TorusFourier TorusSobolev TorusSmooth SobolevLens
open RealSmoothSobolev PeriodicForwardFlow FlowSobolevGroup SobolevSymbol
open CoreTransportSobolev FourierLeray VorticityFourier VorticityInvariants

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

def multiplier (_k : Frequency) : Coefficient →ₗ[ℂ] Coefficient where
  toFun v := pair (v 0) 0
  map_add' u v := by ext i; fin_cases i <;> simp [pair]
  map_smul' c v := by ext i; fin_cases i <;> simp [pair]

theorem multiplier_estimate (s : ℝ) : Estimate s s 1 multiplier := by
  intro k v
  change sobolevWeight s k * ‖pair (v 0) 0‖ ≤ _
  rw [pair_zero_norm, one_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v 0) (sobolevWeight_pos s k).le

def ambientProjection (m : ℕ) : Sobolev (m : ℝ) →L[ℂ] Sobolev (m : ℝ) :=
  operator (Nat.cast_nonneg m) multiplier zero_le_one (multiplier_estimate (m : ℝ))

theorem ambientProjection_fourier (m : ℕ) (v : Sobolev (m : ℝ)) (k : Frequency) :
    fourier (ambientProjection m v).val k = pair (fourier v.val k 0) 0 :=
  operator_fourier _ _ _ _ _ _

def smoothOperator : SmoothField →ₗ[ℝ] SmoothField where
  toFun v := ⟨fun x => (((v : Plane → Plane) x).1, 0),
    (smooth v).fst.prodMk contDiff_const,
    by
      intro x n
      change (((v : Plane → Plane) (x + Periodization.shift 1 n)).1, 0) =
        (((v : Plane → Plane) x).1, 0)
      rw [periodic]⟩
  map_add' u v := by apply Subtype.ext; funext x; simp
  map_smul' c v := by apply Subtype.ext; funext x; simp

@[simp] theorem smoothOperator_apply (v : SmoothField) (x : Plane) :
    (smoothOperator v : Plane → Plane) x = (((v : Plane → Plane) x).1, 0) := rfl

theorem realize_smoothOperator (m : ℕ) (v : SmoothField) :
    realize m (smoothOperator v) = ambientProjection m (realize m v) := by
  apply eq_of_fourier_eq
  intro k
  rw [ambientProjection_fourier]
  ext i
  fin_cases i
  · rw [show (realize m (smoothOperator v)).val = vectorL2
        (ofPeriodicPlanar (smoothOperator v) (smooth _) (periodic _)) from rfl,
      vectorL2_fourier_component]
    change UnitAddTorus.mFourierCoeff (ofPeriodicPlanar v (smooth v) (periodic v) 0).val k =
      fourier (realize m v).val k 0
    exact (vectorL2_fourier_component _ k 0).symm
  · rw [show (realize m (smoothOperator v)).val = vectorL2
        (ofPeriodicPlanar (smoothOperator v) (smooth _) (periodic _)) from rfl,
      vectorL2_fourier_component]
    have he : (ofPeriodicPlanar (smoothOperator v) (smooth _) (periodic _) 1).val = 0 := by
      ext q
      obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
      rfl
    change UnitAddTorus.mFourierCoeff
      (ofPeriodicPlanar (smoothOperator v) (smooth _) (periodic _) 1).val k = 0
    rw [he]
    simp [UnitAddTorus.mFourierCoeff]

theorem smoothOperator_norm_le (m : ℕ) (v : SmoothField) :
    ‖realize m (smoothOperator v)‖ ≤ ‖realize m v‖ := by
  rw [realize_smoothOperator]
  unfold ambientProjection
  simpa only [one_mul] using operator_norm_le (Nat.cast_nonneg m)
    multiplier zero_le_one (multiplier_estimate (m : ℝ)) (realize m v)

theorem smoothOperator_bounded (m : ℕ) : boundedOnSmooth m m smoothOperator :=
  ⟨1, zero_le_one, fun v => by simpa only [one_mul] using smoothOperator_norm_le m v⟩

def projection (m : ℕ) : Space m →L[ℝ] Space m :=
  extendOperator m m smoothOperator (smoothOperator_bounded m)

@[simp] theorem projection_ofSmooth (m : ℕ) (v : SmoothField) :
    projection m (ofSmooth m v) = ofSmooth m (smoothOperator v) :=
  extendOperator_ofSmooth m m smoothOperator (smoothOperator_bounded m) v

theorem ambient_projection_map (m : ℕ) :
    (ambient m).comp (projection m) =
      ((ambientProjection m).restrictScalars ℝ).comp (ambient m) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense m).equalizer
    ((ambient m).continuous.comp (projection m).continuous)
    (((ambientProjection m).restrictScalars ℝ).continuous.comp (ambient m).continuous)
  funext v
  simp only [Function.comp_apply, projection_ofSmooth, ambient_ofSmooth]
  exact realize_smoothOperator m v

theorem ambient_projection (m : ℕ) (v : Space m) :
    ambient m (projection m v) = ambientProjection m (ambient m v) := by
  have h := congrArg (fun T : Space m →L[ℝ] Sobolev (m : ℝ) => T v)
    (ambient_projection_map m)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars'] using h

theorem secondCLM_projection (m : ℕ) (v : Space m) : secondCLM m (projection m v) = 0 := by
  refine (ofSmooth_dense m).induction_on v ?_ ?_
  · exact isClosed_eq ((secondCLM m).continuous.comp (projection m).continuous) continuous_const
  · intro u
    rw [projection_ofSmooth]
    exact secondCLM_ofSmooth_zero m _ (fun _ => rfl)

/-- The fixed space is exactly the actual scalar-encoded subspace. -/
theorem projection_eq_self_iff (m : ℕ) (v : Space m) :
    projection m v = v ↔ secondCLM m v = 0 := by
  constructor
  · intro h
    rw [← h]
    exact secondCLM_projection m v
  · intro h
    apply Subtype.ext
    apply eq_of_fourier_eq
    intro k
    have ha := congrArg (fun w : Sobolev (m : ℝ) => fourier w.val k)
      (ambient_projection m v)
    change fourier (projection m v).val.val k = fourier (ambientProjection m v.val).val k at ha
    rw [ha, ambientProjection_fourier]
    ext i
    fin_cases i
    · rfl
    · have hs : v.val.val 1 = 0 := h
      change (0 : ℂ) = fourier v.val.val k 1
      rw [fourier_component, hs]
      simp [UnitAddTorus.mFourierCoeff]

/-- Physical scalar projection commutes with composition by the actual flow. -/
theorem projection_pullback (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (m : ℕ) (t : ℝ) :
    (projection m).comp (FlowSobolevGroup.pullback Z hdiv m t) =
      (FlowSobolevGroup.pullback Z hdiv m t).comp (projection m) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense m).equalizer
    ((projection m).continuous.comp (FlowSobolevGroup.pullback Z hdiv m t).continuous)
    ((FlowSobolevGroup.pullback Z hdiv m t).continuous.comp (projection m).continuous)
  funext v
  simp only [Function.comp_apply, pullback_ofSmooth, projection_ofSmooth]
  apply congrArg (ofSmooth m)
  apply Subtype.ext
  funext x
  rfl

theorem secondCLM_pullback_zero (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (m : ℕ) (t : ℝ)
    (v : Space m) (hv : secondCLM m v = 0) :
    secondCLM m (FlowSobolevGroup.pullback Z hdiv m t v) = 0 := by
  apply (projection_eq_self_iff m _).mp
  have h := congrArg (fun T : Space m →L[ℝ] Space m => T v)
    (projection_pullback Z hdiv m t)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [(projection_eq_self_iff m v).mpr hv] at h
  exact h

end FlowAnalysis.ScalarVorticity
