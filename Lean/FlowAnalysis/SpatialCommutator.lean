module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# The actual gradient commutator and localization of the pressure correction

All derivatives in this file are Fréchet derivatives of actual functions on
space-time. The mixed-partial symmetry is deduced from `C²` regularity; it is
not supplied as a matrix identity. The resulting physical force is localized
where either the original force or the curl of the reference velocity is
nonzero. The identification of the gradient subtraction with the periodic
Helmholtz projector is a separate analytic input.
-/

namespace FlowAnalysis.SpatialCommutator

open Set

abbrev Vec := Fin 2 → ℝ
abbrev SpaceTime := ℝ × Vec

def timeDirection : SpaceTime := (1, 0)

def spaceDirection (i : Fin 2) : SpaceTime := (0, Pi.single i 1)

noncomputable def spatialGradient (p : SpaceTime → ℝ) (x : SpaceTime) : Vec :=
  fun i => fderiv ℝ p x (spaceDirection i)

noncomputable def curl (U : SpaceTime → Vec) (x : SpaceTime) : ℝ :=
  fderiv ℝ U x (spaceDirection 0) 1 - fderiv ℝ U x (spaceDirection 1) 0

def quarterTurn (v : Vec) : Vec := ![-v 1, v 0]

noncomputable def linearizedOperator (U f : SpaceTime → Vec) (x : SpaceTime) : Vec :=
  fderiv ℝ f x timeDirection + fderiv ℝ f x (0, U x) + fderiv ℝ U x (0, f x)

noncomputable def transportPressure (U : SpaceTime → Vec) (p : SpaceTime → ℝ)
    (x : SpaceTime) : ℝ :=
  fderiv ℝ p x timeDirection + fderiv ℝ p x (0, U x)

noncomputable def skewCorrection (U : SpaceTime → Vec) (p : SpaceTime → ℝ)
    (x : SpaceTime) : Vec :=
  fun i => fderiv ℝ U x (0, spatialGradient p x) i -
    fderiv ℝ p x (0, fderiv ℝ U x (spaceDirection i))

theorem spatial_expansion (v : Vec) :
    (0, v) = v 0 • spaceDirection 0 + v 1 • spaceDirection 1 := by
  ext i
  · simp [spaceDirection]
  · fin_cases i <;> simp [spaceDirection]

theorem linear_spatial_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : SpaceTime →L[ℝ] E) (v : Vec) :
    L (0, v) = v 0 • L (spaceDirection 0) + v 1 • L (spaceDirection 1) := by
  rw [spatial_expansion, map_add, map_smul, map_smul]

theorem spatialGradient_differentiableAt {p : SpaceTime → ℝ} {x : SpaceTime}
    (hp : ContDiffAt ℝ 2 p x) : DifferentiableAt ℝ (spatialGradient p) x := by
  apply differentiableAt_pi.mpr
  intro i
  exact (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt_one |>.clm_apply
    (differentiableAt_const (spaceDirection i))

theorem fderiv_spatialGradient {p : SpaceTime → ℝ} {x : SpaceTime}
    (hp : ContDiffAt ℝ 2 p x) (v : SpaceTime) (i : Fin 2) :
    fderiv ℝ (spatialGradient p) x v i =
      fderiv ℝ (fderiv ℝ p) x v (spaceDirection i) := by
  have hDp := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  change fderiv ℝ (fun a i => fderiv ℝ p a (spaceDirection i)) x v i = _
  rw [fderiv_pi (fun j => hDp.clm_apply
    (differentiableAt_const (spaceDirection j)))]
  simp [fderiv_clm_apply hDp (differentiableAt_const (spaceDirection i))]

theorem transportPressure_formula (U : SpaceTime → Vec) (p : SpaceTime → ℝ)
    (x : SpaceTime) :
    transportPressure U p x = fderiv ℝ p x timeDirection +
      U x 0 * spatialGradient p x 0 + U x 1 * spatialGradient p x 1 := by
  rw [transportPressure, linear_spatial_eval]
  simp only [smul_eq_mul, spatialGradient]
  ring

theorem fderiv_transportPressure {U : SpaceTime → Vec} {p : SpaceTime → ℝ}
    {x : SpaceTime} (hU : DifferentiableAt ℝ U x) (hp : ContDiffAt ℝ 2 p x)
    (v : SpaceTime) :
    fderiv ℝ (transportPressure U p) x v =
      fderiv ℝ (fderiv ℝ p) x v timeDirection +
      fderiv ℝ p x (0, fderiv ℝ U x v) +
      fderiv ℝ (fderiv ℝ p) x v (0, U x) := by
  have hDp := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hV : DifferentiableAt ℝ (fun y => ((0 : ℝ), U y)) x :=
    (differentiableAt_const 0).prodMk hU
  have hDV : fderiv ℝ (fun y => ((0 : ℝ), U y)) x v = (0, fderiv ℝ U x v) := by
    rw [((hasFDerivAt_const (c := (0 : ℝ)) x).prodMk hU.hasFDerivAt).fderiv]
    rfl
  change fderiv ℝ (fun a => fderiv ℝ p a timeDirection + fderiv ℝ p a (0, U a)) x v = _
  rw [fderiv_fun_add
    (hDp.clm_apply (differentiableAt_const timeDirection)) (hDp.clm_apply hV)]
  simp only [add_apply, fderiv_clm_apply hDp hV,
    fderiv_clm_apply hDp (differentiableAt_const timeDirection),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, zero_apply, map_zero, zero_add, hDV]
  ring

/-- The gradient commutator, for actual functions and with
the symmetry of all space-time mixed partials proved from `C²`. -/
theorem gradient_commutator {U : SpaceTime → Vec} {p : SpaceTime → ℝ}
    {x : SpaceTime} (hU : DifferentiableAt ℝ U x) (hp : ContDiffAt ℝ 2 p x) :
    linearizedOperator U (spatialGradient p) x =
      spatialGradient (transportPressure U p) x + skewCorrection U p x := by
  ext i
  simp only [linearizedOperator, Pi.add_apply, fderiv_spatialGradient hp,
    spatialGradient, fderiv_transportPressure hU hp, skewCorrection]
  have ht := hp.isSymmSndFDerivAt (by norm_num) timeDirection (spaceDirection i)
  have hv := hp.isSymmSndFDerivAt (by norm_num) (0, U x) (spaceDirection i)
  rw [ht, hv]
  ring

/-- The skew correction is curl times the quarter-turn of the gradient.
This identity determines its spatial support. -/
theorem skewCorrection_eq_curl (U : SpaceTime → Vec) (p : SpaceTime → ℝ)
    (x : SpaceTime) :
    skewCorrection U p x = curl U x • quarterTurn (spatialGradient p x) := by
  ext i
  fin_cases i <;>
    simp [skewCorrection, linear_spatial_eval, curl, quarterTurn,
      spatialGradient, Pi.smul_apply, smul_eq_mul] <;> ring

theorem skewCorrection_eq_zero_of_curl_eq_zero (U : SpaceTime → Vec)
    (p : SpaceTime → ℝ) (x : SpaceTime) (hcurl : curl U x = 0) :
    skewCorrection U p x = 0 := by
  rw [skewCorrection_eq_curl, hcurl, zero_smul]

noncomputable def correctedForce (h U : SpaceTime → Vec) (p : SpaceTime → ℝ)
    (x : SpaceTime) : Vec := h x - skewCorrection U p x

noncomputable def gradientSubtraction (y : SpaceTime → Vec) (p : SpaceTime → ℝ)
    (x : SpaceTime) : Vec := y x - spatialGradient p x

theorem linearizedOperator_sub {U f g : SpaceTime → Vec} {x : SpaceTime}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    linearizedOperator U (fun y => f y - g y) x =
      linearizedOperator U f x - linearizedOperator U g x := by
  have hsub : ((0 : ℝ), f x - g x) = (0, f x) - (0, g x) := by simp
  simp only [linearizedOperator, fderiv_fun_sub hf hg,
    sub_apply, hsub, map_sub]
  abel

/-- Subtracting the actual gradient produces the full physical linearized
equation. Only the raw transport equation is assumed. -/
theorem corrected_linearized_equation {U y h : SpaceTime → Vec} {p : SpaceTime → ℝ}
    {x : SpaceTime} (hU : DifferentiableAt ℝ U x) (hy : DifferentiableAt ℝ y x)
    (hp : ContDiffAt ℝ 2 p x) (htransport : linearizedOperator U y x = h x) :
    linearizedOperator U (gradientSubtraction y p) x +
      spatialGradient (transportPressure U p) x = correctedForce h U p x := by
  change linearizedOperator U (fun a => y a - spatialGradient p a) x + _ = _
  rw [linearizedOperator_sub hy (spatialGradient_differentiableAt hp),
    htransport, gradient_commutator hU hp]
  simp only [correctedForce]
  abel

theorem correctedForce_support_subset (h U : SpaceTime → Vec) (p : SpaceTime → ℝ) :
    Function.support (correctedForce h U p) ⊆ Function.support h ∪ Function.support (curl U) := by
  intro x hx
  by_contra hnot
  have hh : h x = 0 := by simpa [Function.mem_support] using (not_or.mp hnot).1
  have hc : curl U x = 0 := by simpa [Function.mem_support] using (not_or.mp hnot).2
  exact hx (by simp [correctedForce, hh, skewCorrection_eq_zero_of_curl_eq_zero U p x hc])

theorem correctedForce_tsupport_subset (h U : SpaceTime → Vec) (p : SpaceTime → ℝ) :
    tsupport (correctedForce h U p) ⊆ tsupport h ∪ tsupport (curl U) := by
  rw [tsupport, tsupport, tsupport, ← closure_union]
  exact closure_mono (correctedForce_support_subset h U p)

theorem correctedForce_supported_in_closed {h U : SpaceTime → Vec} {p : SpaceTime → ℝ}
    {K : Set SpaceTime} (hK : IsClosed K)
    (hh : Function.support h ⊆ K) (hc : Function.support (curl U) ⊆ K) :
    tsupport (correctedForce h U p) ⊆ K := by
  exact closure_minimal ((correctedForce_support_subset h U p).trans
    (union_subset hh hc)) hK

theorem fderiv_component {U : SpaceTime → Vec} {x : SpaceTime}
    (hU : DifferentiableAt ℝ U x) (v : SpaceTime) (i : Fin 2) :
    fderiv ℝ (fun a => U a i) x v = fderiv ℝ U x v i := by
  have h := ((ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp x
    hU.hasFDerivAt).fderiv
  exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L v) h

noncomputable def kineticEnergy (U : SpaceTime → Vec) (x : SpaceTime) : ℝ :=
  (1 / 2 : ℝ) * (U x 0 * U x 0 + U x 1 * U x 1)

theorem fderiv_kineticEnergy {U : SpaceTime → Vec} {x : SpaceTime}
    (hU : DifferentiableAt ℝ U x) (v : SpaceTime) :
    fderiv ℝ (kineticEnergy U) x v =
      U x 0 * fderiv ℝ U x v 0 + U x 1 * fderiv ℝ U x v 1 := by
  have h₀ : DifferentiableAt ℝ (fun a => U a 0) x := differentiableAt_pi.mp hU 0
  have h₁ : DifferentiableAt ℝ (fun a => U a 1) x := differentiableAt_pi.mp hU 1
  have hE := (((h₀.hasFDerivAt.mul h₀.hasFDerivAt).add
    (h₁.hasFDerivAt.mul h₁.hasFDerivAt)).const_mul (1 / 2 : ℝ)).fderiv
  have hEv := congrArg (fun L : SpaceTime →L[ℝ] ℝ => L v) hE
  dsimp only [Pi.mul_apply, Pi.add_apply] at hEv
  change fderiv ℝ (fun a => (1 / 2 : ℝ) * (U a 0 * U a 0 + U a 1 * U a 1)) x v = _
  rw [hEv]
  simp only [add_apply, smul_apply,
    smul_eq_mul, fderiv_component hU]
  ring

/-- The convection/gradient/curl identity for an actual differentiable field,
rather than an arbitrary first-order matrix jet. -/
theorem convection_gradient_curl {U : SpaceTime → Vec} {x : SpaceTime}
    (hU : DifferentiableAt ℝ U x) :
    fderiv ℝ U x (0, U x) =
      spatialGradient (kineticEnergy U) x + curl U x • quarterTurn (U x) := by
  ext i
  fin_cases i <;>
    simp [spatialGradient, fderiv_kineticEnergy hU, linear_spatial_eval,
      curl, quarterTurn, smul_eq_mul] <;> ring

noncomputable def timePartial (p : SpaceTime → ℝ) (x : SpaceTime) : ℝ :=
  fderiv ℝ p x timeDirection

theorem fderiv_timePartial {p : SpaceTime → ℝ} {x : SpaceTime}
    (hp : ContDiffAt ℝ 2 p x) (v : SpaceTime) :
    fderiv ℝ (timePartial p) x v =
      fderiv ℝ (fderiv ℝ p) x v timeDirection := by
  have hDp := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  change fderiv ℝ (fun a => fderiv ℝ p a timeDirection) x v = _
  simp [fderiv_clm_apply hDp (differentiableAt_const timeDirection)]

theorem timeDerivative_spatialGradient {p : SpaceTime → ℝ} {x : SpaceTime}
    (hp : ContDiffAt ℝ 2 p x) :
    fderiv ℝ (spatialGradient p) x timeDirection = spatialGradient (timePartial p) x := by
  ext i
  rw [fderiv_spatialGradient hp]
  exact (hp.isSymmSndFDerivAt (by norm_num) timeDirection (spaceDirection i)).trans
    (fderiv_timePartial hp (spaceDirection i)).symm

noncomputable def physicalEulerForce (H U : SpaceTime → Vec) (x : SpaceTime) : Vec :=
  fderiv ℝ H x timeDirection + curl U x • quarterTurn (U x)

/-- When the reference velocity has the Helmholtz form `U = H + ∇γ`, its
Euler residual differs from the explicitly localized physical force by an
actual gradient. The Helmholtz decomposition itself is visible in `hdecomp`. -/
theorem euler_residual_gradient {U H : SpaceTime → Vec} {γ : SpaceTime → ℝ}
    {x : SpaceTime} (hU : DifferentiableAt ℝ U x) (hH : DifferentiableAt ℝ H x)
    (hγ : ContDiffAt ℝ 2 γ x)
    (hdecomp : U = fun a => H a + spatialGradient γ a) :
    fderiv ℝ U x timeDirection + fderiv ℝ U x (0, U x) =
      physicalEulerForce H U x +
        spatialGradient (fun a => timePartial γ a + kineticEnergy U a) x := by
  have htime : fderiv ℝ U x timeDirection = fderiv ℝ H x timeDirection +
      spatialGradient (timePartial γ) x := by
    conv_lhs => rw [hdecomp]
    rw [fderiv_fun_add hH (spatialGradient_differentiableAt hγ),
      add_apply, timeDerivative_spatialGradient hγ]
  have hDt : DifferentiableAt ℝ (timePartial γ) x :=
    (hγ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one |>.clm_apply
      (differentiableAt_const timeDirection)
  have hE : DifferentiableAt ℝ (kineticEnergy U) x := by
    exact (((differentiableAt_pi.mp hU 0).mul (differentiableAt_pi.mp hU 0)).add
      ((differentiableAt_pi.mp hU 1).mul (differentiableAt_pi.mp hU 1))).const_mul (1 / 2 : ℝ)
  rw [htime, convection_gradient_curl hU]
  ext i
  simp only [physicalEulerForce, Pi.add_apply, spatialGradient,
    fderiv_fun_add hDt hE, add_apply]
  ring

theorem timeDerivative_eq_zero_off_tsupport (H : SpaceTime → Vec) {x : SpaceTime}
    (hx : x ∉ tsupport H) : fderiv ℝ H x timeDirection = 0 := by
  have heq : H =ᶠ[nhds x] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact Function.notMem_support.mp (fun h => hy (subset_closure h))
  simpa using congrArg (fun L : SpaceTime →L[ℝ] Vec => L timeDirection) heq.fderiv_eq

theorem physicalEulerForce_tsupport_subset (H U : SpaceTime → Vec) :
    tsupport (physicalEulerForce H U) ⊆ tsupport H ∪ tsupport (curl U) := by
  apply closure_minimal
  · intro x hx
    by_contra hnot
    have hH := timeDerivative_eq_zero_off_tsupport H (not_or.mp hnot).1
    have hc : curl U x = 0 := Function.notMem_support.mp
      (fun h => (not_or.mp hnot).2 (subset_closure h))
    exact hx (by simp [physicalEulerForce, hH, hc])
  · exact isClosed_closure.union isClosed_closure

end FlowAnalysis.SpatialCommutator
