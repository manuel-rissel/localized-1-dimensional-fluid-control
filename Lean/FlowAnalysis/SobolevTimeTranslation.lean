module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusSolenoidal
public import FlowAnalysis.SobolevBochner

@[expose] public section

/-!
# Actual time differentiation of translated smooth fields in H^m

The time derivative is proved in the genuine Sobolev norm. First, a
pointwise physical fundamental-theorem-of-calculus identity is identified
with an H^m-valued interval integral through the actual bounded inclusions.
The Banach-valued fundamental theorem of calculus then gives HasDerivAt in
H^m. Composition with a scalar clock supplies the moving-vortex path used
in the return construction. No Sobolev differentiability is a premise.
-/

noncomputable section

namespace FlowAnalysis.SobolevTimeTranslation

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev TorusSmooth
open SmoothSobolev SobolevTranslation SobolevBochner TorusSolenoidal
open scoped Topology

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Actual constant directional differentiation commutes with translation. -/
theorem vectorDirectional_translate (u : SmoothVector) (z d : Plane) :
    vectorDirectional (translateVector u z) d = translateVector (vectorDirectional u d) z := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  change fderiv ℝ (fun x => pullback (u i).val (x - z)) p d =
    fderiv ℝ (pullback (u i).val) (p - z) d
  rw [fderiv_comp_sub]

theorem hasZeroDivergence_translate (u : SmoothVector) (hu : HasZeroDivergence u)
    (z : Plane) : HasZeroDivergence (translateVector u z) := by
  intro p
  change fderiv ℝ (fun x => pullback (u 0).val (x - z)) p (1, 0) +
    fderiv ℝ (fun x => pullback (u 1).val (x - z)) p (0, 1) = 0
  rw [fderiv_comp_sub, fderiv_comp_sub]
  exact hu (p - z)

/-- Evaluation of one complex coordinate of an actual continuous vector field. -/
def coordinateEvaluation (q : Torus) (i : Fin 2) : C(Torus, Coefficient) →L[ℝ] ℂ :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℂ) i).comp (ContinuousMap.evalCLM ℝ q)

@[simp] theorem coordinateEvaluation_apply (q : Torus) (i : Fin 2)
    (f : C(Torus, Coefficient)) : coordinateEvaluation q i f = f q i := rfl

def lineTranslate (m : ℕ) (u : SmoothVector) (z d : Plane) (t : ℝ) : Sobolev (m : ℝ) :=
  translateSobolev m u (z + t • d)

def lineVelocity (m : ℕ) (u : SmoothVector) (z d : Plane) (t : ℝ) : Sobolev (m : ℝ) :=
  -translateSobolev m (vectorDirectional u d) (z + t • d)

def lineContinuous (u : SmoothVector) (z d : Plane) (t : ℝ) : C(Torus, Coefficient) :=
  vectorContinuous (translateVector u (z + t • d))

def lineContinuousVelocity (u : SmoothVector) (z d : Plane) (t : ℝ) :
    C(Torus, Coefficient) := -vectorContinuous (translateVector (vectorDirectional u d) (z + t • d))

theorem continuous_lineTranslate (m : ℕ) (u : SmoothVector) (z d : Plane) :
    Continuous (lineTranslate m u z d) :=
  (continuous_translateSobolev m u).comp (continuous_const.add (continuous_id.smul continuous_const))

theorem continuous_lineVelocity (m : ℕ) (u : SmoothVector) (z d : Plane) :
    Continuous (lineVelocity m u z d) :=
  ((continuous_translateSobolev m (vectorDirectional u d)).comp
    (continuous_const.add (continuous_id.smul continuous_const))).neg

theorem continuous_lineContinuous (u : SmoothVector) (z d : Plane) :
    Continuous (lineContinuous u z d) :=
  (continuous_translateContinuous u).comp
    (continuous_const.add (continuous_id.smul continuous_const))

theorem continuous_lineContinuousVelocity (u : SmoothVector) (z d : Plane) :
    Continuous (lineContinuousVelocity u z d) :=
  ((continuous_translateContinuous (vectorDirectional u d)).comp
    (continuous_const.add (continuous_id.smul continuous_const))).neg

/-- The physical scalar chain rule at every actual planar point. -/
theorem hasDerivAt_pullback_line (f : SmoothScalar) (z d p : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pullback f.val (p - (z + s • d)))
      (-fderiv ℝ (pullback f.val) (p - (z + t • d)) d) t := by
  have hline : HasDerivAt (fun s : ℝ => p - (z + s • d)) (-d) t := by
    simpa [Pi.sub_def, Pi.add_def] using (hasDerivAt_const t p).sub
      ((hasDerivAt_const t z).add ((hasDerivAt_id t).smul_const d))
  simpa only [map_neg, Function.comp_def] using
    ((f.property.differentiable (by simp) (p - (z + t • d))).hasFDerivAt.comp_hasDerivAt t hline)

/-- Each coordinate of the continuous representative has the displayed
actual time derivative, before passing to any equivalence class. -/
theorem hasDerivAt_lineContinuous_coordinate (u : SmoothVector) (z d : Plane)
    (q : Torus) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => lineContinuous u z d s q i)
      (lineContinuousVelocity u z d t q i) t := by
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  exact hasDerivAt_pullback_line (u i) z d p t

/-- The physical coordinate FTC identifies an actual continuous-function
valued interval integral. Both orientations of the time interval are allowed. -/
theorem integral_lineContinuousVelocity (u : SmoothVector) (z d : Plane) (a b : ℝ) :
    (∫ t in a..b, lineContinuousVelocity u z d t) =
      lineContinuous u z d b - lineContinuous u z d a := by
  apply ContinuousMap.ext
  intro q
  apply PiLp.ext
  intro i
  change coordinateEvaluation q i (∫ t in a..b, lineContinuousVelocity u z d t) =
    lineContinuous u z d b q i - lineContinuous u z d a q i
  rw [← (coordinateEvaluation q i).intervalIntegral_comp_comm
    ((continuous_lineContinuousVelocity u z d).intervalIntegrable a b)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_lineContinuous_coordinate u z d q i t)
    (((coordinateEvaluation q i).continuous.comp
      (continuous_lineContinuousVelocity u z d)).intervalIntegrable a b)

theorem lineVelocity_underlying (m : ℕ) (u : SmoothVector) (z d : Plane) (t : ℝ) :
    (lineVelocity m u z d t).1 = continuousToL2 (lineContinuousVelocity u z d t) := by
  change -(ofContinuous (vectorContinuous (translateVector (vectorDirectional u d) (z + t • d)))) =
    continuousToL2 (-vectorContinuous (translateVector (vectorDirectional u d) (z + t • d)))
  rw [map_neg]
  rfl

/-- The actual H^m-valued interval integral equals the increment of the
translated Sobolev field. Its integrability follows from proved continuity. -/
theorem integral_lineVelocity (m : ℕ) (u : SmoothVector) (z d : Plane) (a b : ℝ) :
    (∫ t in a..b, lineVelocity m u z d t) =
      lineTranslate m u z d b - lineTranslate m u z d a := by
  let : CompleteSpace (Sobolev (m : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg m)
  apply Subtype.ext
  change inclusion (m : ℝ) (Nat.cast_nonneg m) (∫ t in a..b, lineVelocity m u z d t) = _
  rw [← (inclusion (m : ℝ) (Nat.cast_nonneg m)).intervalIntegral_comp_comm
    ((continuous_lineVelocity m u z d).intervalIntegrable a b)]
  change (∫ t in a..b, (lineVelocity m u z d t).1) = _
  simp_rw [lineVelocity_underlying]
  rw [continuousToL2.intervalIntegral_comp_comm
    ((continuous_lineContinuousVelocity u z d).intervalIntegrable a b),
    integral_lineContinuousVelocity, map_sub]
  rfl

/-- Genuine differentiation in the Sobolev norm, obtained from the Banach
FTC after the physical interval integral has been identified. -/
theorem hasDerivAt_lineTranslate (m : ℕ) (u : SmoothVector) (z d : Plane) (t : ℝ) :
    HasDerivAt (lineTranslate m u z d) (lineVelocity m u z d t) t := by
  let : CompleteSpace (Sobolev (m : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg m)
  have hc := continuous_lineVelocity m u z d
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const
      (lineTranslate m u z d 0)
  have heq : (fun s : ℝ => (∫ r in 0..s, lineVelocity m u z d r) +
      lineTranslate m u z d 0) = lineTranslate m u z d := by
    funext s
    rw [integral_lineVelocity]
    abel
  rw [heq] at hd
  exact hd

/-- A differentiable scalar clock produces an actual H^m moving-field
derivative. Only the ordinary scalar derivative of the clock is a premise. -/
theorem hasDerivAt_clockTranslate (m : ℕ) (u : SmoothVector) (z d : Plane)
    {c : ℝ → ℝ} {c' t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s : ℝ => translateSobolev m u (z + c s • d))
      (c' • (-translateSobolev m (vectorDirectional u d) (z + c t • d))) t :=
  (hasDerivAt_lineTranslate m u z d (c t)).scomp t hc

/-- Equivalent velocity formula using the actual directional derivative
of the current translated field. -/
theorem hasDerivAt_clockTranslate_directional (m : ℕ) (u : SmoothVector) (z d : Plane)
    {c : ℝ → ℝ} {c' t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s : ℝ => translateSobolev m u (z + c s • d))
      (-(c' • directionalSobolev m (translateVector u (z + c t • d)) d)) t := by
  have h := hasDerivAt_clockTranslate m u z d hc
  simpa only [directionalSobolev, vectorDirectional_translate, translateSobolev, smul_neg] using h

theorem projection_lineVelocity (m : ℕ) (u : SmoothVector) (hu : HasZeroDivergence u)
    (z d : Plane) (t : ℝ) :
    projection (m : ℝ) (lineVelocity m u z d t) = lineVelocity m u z d t := by
  simpa only [directionalSobolev, vectorDirectional_translate, lineVelocity,
    translateSobolev, map_neg] using congrArg Neg.neg
      (projection_directionalSobolev m (translateVector u (z + t • d))
        (hasZeroDivergence_translate u hu _) d)

end FlowAnalysis.SobolevTimeTranslation
