module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GlobalBackgroundEvolution
public import FlowAnalysis.NormalizedParametricHelmholtz

@[expose] public section

/-!
# The actual gradient commutator in the physical product-plane coordinates

All space-time derivatives are genuine Frechet derivatives.  This version
uses exactly the R x R representation employed by the constructed return
flow and canonical Helmholtz potential.  Mixed-partial symmetry follows
from C2 regularity.  The resulting pressure correction is curl U times
the quarter-turn of the actual gradient, so its localization is explicit.
-/

noncomputable section

namespace FlowAnalysis.PlanarSpacetimeCommutator

open Set PhysicalStress PeriodicStationarity GlobalVectorCalculus
open GlobalBackgroundEvolution

abbrev Plane := ℝ × ℝ
abbrev SpaceTime := ℝ × Plane

def timeDirection : SpaceTime := (1, 0)
def firstDirection : SpaceTime := (0, (1, 0))
def secondDirection : SpaceTime := (0, (0, 1))

def spatialGradient (p : SpaceTime → ℝ) (x : SpaceTime) : Plane :=
  (fderiv ℝ p x firstDirection, fderiv ℝ p x secondDirection)

def curl (U : SpaceTime → Plane) (x : SpaceTime) : ℝ :=
  (fderiv ℝ U x firstDirection).2 - (fderiv ℝ U x secondDirection).1

def linearizedOperator (U y : SpaceTime → Plane) (x : SpaceTime) : Plane :=
  fderiv ℝ y x timeDirection + fderiv ℝ y x (0, U x) + fderiv ℝ U x (0, y x)

def transportPressure (U : SpaceTime → Plane) (p : SpaceTime → ℝ)
    (x : SpaceTime) : ℝ :=
  fderiv ℝ p x timeDirection + fderiv ℝ p x (0, U x)

def skewCorrection (U : SpaceTime → Plane) (p : SpaceTime → ℝ)
    (x : SpaceTime) : Plane :=
  ((fderiv ℝ U x (0, spatialGradient p x)).1 -
      fderiv ℝ p x (0, fderiv ℝ U x firstDirection),
   (fderiv ℝ U x (0, spatialGradient p x)).2 -
      fderiv ℝ p x (0, fderiv ℝ U x secondDirection))

theorem spatial_expansion (v : Plane) :
    ((0 : ℝ), v) = v.1 • firstDirection + v.2 • secondDirection := by
  ext <;> simp [firstDirection, secondDirection]

theorem linear_spatial_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : SpaceTime →L[ℝ] E) (v : Plane) :
    L (0, v) = v.1 • L firstDirection + v.2 • L secondDirection := by
  rw [spatial_expansion, map_add, map_smul, map_smul]

theorem spatialGradient_differentiableAt {p : SpaceTime → ℝ} {x : SpaceTime}
    (hp : ContDiffAt ℝ 2 p x) : DifferentiableAt ℝ (spatialGradient p) x := by
  have hD := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hD.clm_apply (differentiableAt_const firstDirection)).prodMk
    (hD.clm_apply (differentiableAt_const secondDirection))

theorem fderiv_spatialGradient {p : SpaceTime → ℝ} {x : SpaceTime}
    (hp : ContDiffAt ℝ 2 p x) (v : SpaceTime) :
    fderiv ℝ (spatialGradient p) x v =
      (fderiv ℝ (fderiv ℝ p) x v firstDirection,
       fderiv ℝ (fderiv ℝ p) x v secondDirection) := by
  have hD := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fun a => (fderiv ℝ p a firstDirection,
    fderiv ℝ p a secondDirection)) x v = _
  rw [(hD.clm_apply (differentiableAt_const firstDirection)).fderiv_prodMk
    (hD.clm_apply (differentiableAt_const secondDirection))]
  simp only [ContinuousLinearMap.prod_apply,
    fderiv_clm_apply hD (differentiableAt_const firstDirection),
    fderiv_clm_apply hD (differentiableAt_const secondDirection),
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_const_apply,
    zero_apply, map_zero, zero_add]

theorem fderiv_transportPressure {U : SpaceTime → Plane} {p : SpaceTime → ℝ}
    {x : SpaceTime} (hU : DifferentiableAt ℝ U x) (hp : ContDiffAt ℝ 2 p x)
    (v : SpaceTime) :
    fderiv ℝ (transportPressure U p) x v =
      fderiv ℝ (fderiv ℝ p) x v timeDirection +
      fderiv ℝ p x (0, fderiv ℝ U x v) +
      fderiv ℝ (fderiv ℝ p) x v (0, U x) := by
  have hD := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hV : DifferentiableAt ℝ (fun y => ((0 : ℝ), U y)) x :=
    (differentiableAt_const 0).prodMk hU
  have hDV : fderiv ℝ (fun y => ((0 : ℝ), U y)) x v =
      (0, fderiv ℝ U x v) := by
    rw [((hasFDerivAt_const (c := (0 : ℝ)) x).prodMk hU.hasFDerivAt).fderiv]
    rfl
  change fderiv ℝ (fun a => fderiv ℝ p a timeDirection + fderiv ℝ p a (0, U a)) x v = _
  rw [fderiv_fun_add (hD.clm_apply (differentiableAt_const timeDirection))
    (hD.clm_apply hV)]
  simp only [add_apply, fderiv_clm_apply hD hV,
    fderiv_clm_apply hD (differentiableAt_const timeDirection),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, zero_apply, map_zero, zero_add, hDV]
  ring

/-- The full derivative commutator, including the transpose term, is
derived from actual space-time mixed-partial symmetry. -/
theorem gradient_commutator {U : SpaceTime → Plane} {p : SpaceTime → ℝ}
    {x : SpaceTime} (hU : DifferentiableAt ℝ U x) (hp : ContDiffAt ℝ 2 p x) :
    linearizedOperator U (spatialGradient p) x =
      spatialGradient (transportPressure U p) x + skewCorrection U p x := by
  apply Prod.ext
  · simp only [linearizedOperator, Prod.fst_add, fderiv_spatialGradient hp,
      spatialGradient, fderiv_transportPressure hU hp, skewCorrection]
    rw [hp.isSymmSndFDerivAt (by norm_num) timeDirection firstDirection,
      hp.isSymmSndFDerivAt (by norm_num) (0, U x) firstDirection]
    ring
  · simp only [linearizedOperator, Prod.snd_add, fderiv_spatialGradient hp,
      spatialGradient, fderiv_transportPressure hU hp, skewCorrection]
    rw [hp.isSymmSndFDerivAt (by norm_num) timeDirection secondDirection,
      hp.isSymmSndFDerivAt (by norm_num) (0, U x) secondDirection]
    ring

theorem skewCorrection_eq_curl (U : SpaceTime → Plane) (p : SpaceTime → ℝ)
    (x : SpaceTime) :
    skewCorrection U p x = curl U x • quarterTurn (spatialGradient p x) := by
  apply Prod.ext <;>
    simp [skewCorrection, linear_spatial_eval, curl, quarterTurn,
      spatialGradient, smul_eq_mul] <;> ring

theorem linearizedOperator_add {U y z : SpaceTime → Plane} {x : SpaceTime}
    (hy : DifferentiableAt ℝ y x) (hz : DifferentiableAt ℝ z x) :
    linearizedOperator U (fun q => y q + z q) x =
      linearizedOperator U y x + linearizedOperator U z x := by
  have he : ((0 : ℝ), y x + z x) = (0, y x) + (0, z x) := by simp
  simp only [linearizedOperator, fderiv_fun_add hy hz,
    add_apply, he, map_add]
  abel

def gradientAddition (y : SpaceTime → Plane) (p : SpaceTime → ℝ)
    (x : SpaceTime) : Plane := y x + spatialGradient p x

def correctedForce (h U : SpaceTime → Plane) (p : SpaceTime → ℝ)
    (x : SpaceTime) : Plane := h x + skewCorrection U p x

/-- This sign matches the project's canonical potential: z=y+grad p,
where -Delta p=div y.  The physical pressure is -transportPressure U p. -/
theorem corrected_linearized_equation {U y h : SpaceTime → Plane} {p : SpaceTime → ℝ}
    {x : SpaceTime} (hU : DifferentiableAt ℝ U x) (hy : DifferentiableAt ℝ y x)
    (hp : ContDiffAt ℝ 2 p x) (heq : linearizedOperator U y x = h x) :
    linearizedOperator U (gradientAddition y p) x =
      correctedForce h U p x + spatialGradient (transportPressure U p) x := by
  change linearizedOperator U (fun q => y q + spatialGradient p q) x = _
  rw [linearizedOperator_add hy (spatialGradient_differentiableAt hp),
    heq, gradient_commutator hU hp]
  unfold correctedForce
  abel

theorem correctedForce_tsupport_subset (h U : SpaceTime → Plane) (p : SpaceTime → ℝ) :
    tsupport (correctedForce h U p) ⊆ tsupport h ∪ tsupport (curl U) := by
  apply closure_minimal _ (isClosed_tsupport h |>.union (isClosed_tsupport (curl U)))
  intro x hx
  by_contra hn
  have hh := image_eq_zero_of_notMem_tsupport (not_or.mp hn).1
  have hc := image_eq_zero_of_notMem_tsupport (not_or.mp hn).2
  exact hx (by simp [correctedForce, skewCorrection_eq_curl, hh, hc])

/-- Restriction of the actual joint derivative to a spatial slice. -/
theorem fderiv_slice_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : SpaceTime → V) {t : ℝ} {x : Plane}
    (hF : DifferentiableAt ℝ F (t, x)) (v : Plane) :
    fderiv ℝ (fun y => F (t, y)) x v = fderiv ℝ F (t, x) (0, v) := by
  have hd := hF.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  exact congrArg (fun A : Plane →L[ℝ] V => A v) hd.fderiv

theorem spatialGradient_eq_slice (p : SpaceTime → ℝ) {t : ℝ} {x : Plane}
    (hp : DifferentiableAt ℝ p (t, x)) :
    spatialGradient p (t, x) = planarGradient (fun y => p (t, y)) x := by
  simp only [spatialGradient, planarGradient, fderiv_slice_apply p hp,
    firstDirection, secondDirection]

theorem curl_eq_slice (U : SpaceTime → Plane) {t : ℝ} {x : Plane}
    (hU : DifferentiableAt ℝ U (t, x)) :
    curl U (t, x) = planarCurl (fun y => U (t, y)) x := by
  have hs : DifferentiableAt ℝ (fun y => U (t, y)) x :=
    hU.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  change ((fderiv ℝ U (t, x)) (0, (1, 0))).2 -
    ((fderiv ℝ U (t, x)) (0, (0, 1))).1 =
      directional (fun y => (U (t, y)).2) (1, 0) x -
        directional (fun y => (U (t, y)).1) (0, 1) x
  rw [← fderiv_slice_apply U hU (1, 0), ← fderiv_slice_apply U hU (0, 1)]
  simp only [directional, fderiv.fst hs, fderiv.snd hs,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']

theorem linearizedOperator_eq_physical (U y : ℝ → Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U))
    (hy : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry y)) (t : ℝ) (x : Plane) :
    linearizedOperator (Function.uncurry U) (Function.uncurry y) (t, x) =
      timeDerivative y t x + transport (U t) (y t) x + transport (y t) (U t) x := by
  simp only [linearizedOperator, timeDerivative, timeDirection, transport]
  have hys : fderiv ℝ (y t) x (U t x) =
      fderiv ℝ (Function.uncurry y) (t, x) (0, U t x) :=
    fderiv_slice_apply (Function.uncurry y) (hy.differentiable (by simp) (t, x)) _
  have hUs : fderiv ℝ (U t) x (y t x) =
      fderiv ℝ (Function.uncurry U) (t, x) (0, y t x) :=
    fderiv_slice_apply (Function.uncurry U) (hU.differentiable (by simp) (t, x)) _
  rw [hys, hUs]
  rfl

end FlowAnalysis.PlanarSpacetimeCommutator
