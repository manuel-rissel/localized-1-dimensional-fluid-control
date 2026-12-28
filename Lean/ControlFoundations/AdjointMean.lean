module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.NormalizedLocalizedBump
public import FlowAnalysis.PhysicalMeanZeroDensity

/-!
# The constant part of the adjoint one-form

For a unit-mass bump supported in the control region, center a vector
test by subtracting that bump times its mean. On the dual side this
subtracts the constant covector determined by the two bump pairings.
The operation is bounded at every Sobolev order.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointMean
open Set MeasureTheory FlowAnalysis TorusFourier TorusSobolev PhysicalMean
open RealSmoothSobolev PhysicalControlMomentum PhysicalMeanZeroDensity
open NormalizedLocalizedBump LocalTorusForcing

attribute [local irreducible] TorusSobolev.HasOrder

variable {ω : Set Torus}

def bump (d : Data ω) : (ℝ × ℝ) →ₗ[ℝ] SmoothField where
  toFun x := ⟨fun p => lift d p • x, (lift_contDiff d).smul contDiff_const,
    fun p k => by simp only [lift_periodic]⟩
  map_add' x y := Subtype.ext (funext fun p => smul_add (lift d p) x y)
  map_smul' a x := Subtype.ext (funext fun p => smul_comm (lift d p) a x)

theorem bump_support (d : Data ω) (x : ℝ × ℝ) :
    tsupport (quotient (bump d x) (smooth _) (periodic _)) ⊆ ω := by
  refine Subset.trans ?_ d.localized
  apply closure_mono
  intro q hq
  obtain ⟨p,rfl⟩ := toTorus_surjective q
  change d.value (toTorus p) ≠ 0
  intro he
  apply hq
  change d.value (toTorus p) • x = 0
  rw [he,zero_smul]

theorem mean_bump (d : Data ω) (x : ℝ × ℝ) : physicalMean (bump d x) = x := by
  change (∫ p in Periodization.cell 1, lift d p • x) = x
  rw [integral_smul_const, lift_integral, one_smul]

def average : SmoothField →ₗ[ℝ] (ℝ × ℝ) where
  toFun F := physicalMean F
  map_add' F G := physicalMean_add _ _ (smooth F).continuous (smooth G).continuous
  map_smul' a F := integral_smul a (F : (ℝ × ℝ) → ℝ × ℝ)

def center (d : Data ω) : SmoothField →ₗ[ℝ] SmoothField :=
  LinearMap.id - (bump d).comp average

theorem center_eq (d : Data ω) (F : SmoothField) :
    center d F = F - bump d (physicalMean F) := rfl

theorem mean_center (d : Data ω) (F : SmoothField) : physicalMean (center d F) = 0 := by
  change average (F - bump d (physicalMean F)) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (mean_bump d (physicalMean F)).symm

theorem support_center (d : Data ω) (F : SmoothField)
    (hs : tsupport (quotient F (smooth _) (periodic _)) ⊆ ω) :
    tsupport (quotient (center d F) (smooth _) (periodic _)) ⊆ ω := by
  let G := bump d (physicalMean F)
  have he : (quotient (center d F) (smooth _) (periodic _) : Torus → ℝ × ℝ) =
      fun q => quotient F (smooth _) (periodic _) q - quotient G (smooth _) (periodic _) q := by
    funext q
    obtain ⟨p,rfl⟩ := toTorus_surjective q
    rfl
  rw [he]
  exact (tsupport_sub _ _).trans (union_subset hs (bump_support d _))

def realMean (m : ℕ) : Sobolev (m:ℝ) →L[ℝ] (ℝ × ℝ) :=
  let c := fun i : Fin 2 => Complex.reCLM.comp
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℂ) i).comp (momentum m))
  (c 0).prod (c 1)

theorem realMean_realize (m : ℕ) (F : SmoothField) : realMean m (realize m F) = physicalMean F := by
  apply Prod.ext
  · exact congrArg Complex.re (fourierMean_first m F (smooth _) (periodic _))
  · exact congrArg Complex.re (fourierMean_second m F (smooth _) (periodic _))

def centeredProjection (d : Data ω) (m : ℕ) : Sobolev (m:ℝ) →L[ℝ] Sobolev (m:ℝ) :=
  let B := LinearMap.toContinuousLinearMap ((realize m).comp (bump d))
  ((projection (m:ℝ)).restrictScalars ℝ).comp (ContinuousLinearMap.id ℝ _ - B.comp (realMean m))

theorem centeredProjection_realize (d : Data ω) (m : ℕ) (F : SmoothField) :
    centeredProjection d m (realize m F) = realize m (lerayField (center d F)) := by
  change projection (m:ℝ) (realize m F - realize m (bump d (realMean m (realize m F)))) = _
  rw [realMean_realize,realize_lerayField,center_eq,← map_sub (realize m)]

end ControlFoundations.AdjointMean
