module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.CharacteristicControl
public import FlowAnalysis.PeriodicMomentum

@[expose] public section

/-!
# The localized mean correction for the characteristic control

This file carries out the product-rule computation for the added bump, proves
its support properties using actual spatial derivatives, and proves the
mean-defect derivative for classical periodic fields by differentiation under
the integral and periodic integration by parts.  In particular, the formula
for the mean-defect derivative does not assume an integral cancellation.

These results apply to a regular raw characteristic field.  Construction of
all higher Sobolev estimates for that field and identification of classical
representatives with the Sobolev spaces remain outside this module.
-/

open MeasureTheory Set
open scoped Topology

namespace FlowAnalysis.CharacteristicMean

noncomputable section

section LocalCorrection

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Add the normalized spatial bump times the time-dependent mean defect. -/
def correctedField (y : ℝ → E → V) (χ : E → ℝ) (ℓ : ℝ → V) (t : ℝ) (x : E) : V :=
  y t x + χ x • ℓ t

/-- Every added term in the forcing is specified by the actual product rule.
The spatial coefficient is Mathlib's actual Fréchet derivative of the bump. -/
def correctedControl (h : ℝ → E → V) (χ : E → ℝ) (ℓ ℓ' : ℝ → V)
    (U : ℝ → E → E) (A : ℝ → E → V →L[ℝ] V) (t : ℝ) (x : E) : V :=
  h t x + χ x • ℓ' t + (fderiv ℝ χ x (U t x)) • ℓ t + χ x • A t x (ℓ t)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem correctedField_hasDerivAt (y : ℝ → E → V) (χ : E → ℝ) (ℓ : ℝ → V)
    (t : ℝ) (x : E) (yt ℓt : V)
    (hy : HasDerivAt (fun s => y s x) yt t) (hℓ : HasDerivAt ℓ ℓt t) :
    HasDerivAt (fun s => correctedField y χ ℓ s x) (yt + χ x • ℓt) t := by
  unfold correctedField
  simpa only [zero_smul, zero_add, add_zero] using
    hy.fun_add ((hasDerivAt_const t (χ x)).fun_smul hℓ)

theorem correctedField_hasFDerivAt (y : ℝ → E → V) (χ : E → ℝ) (ℓ : ℝ → V)
    (t : ℝ) (x : E) (Dy : E →L[ℝ] V)
    (hy : HasFDerivAt (y t) Dy x) (hχ : DifferentiableAt ℝ χ x) :
    HasFDerivAt (correctedField y χ ℓ t)
      (Dy + (fderiv ℝ χ x).smulRight (ℓ t)) x := by
  unfold correctedField
  exact hy.add (hχ.hasFDerivAt.smul_const (ℓ t))

/-- The corrected transport equation follows from actual time and space
product rules.  The equation for the raw field is the explicit input supplied
by the characteristic-control module and its chain rule. -/
theorem corrected_transport_equation (y h : ℝ → E → V) (χ : E → ℝ)
    (ℓ ℓ' : ℝ → V) (U : ℝ → E → E) (A : ℝ → E → V →L[ℝ] V)
    (t : ℝ) (x : E) (yt : V) (Dy : E →L[ℝ] V)
    (hytime : HasDerivAt (fun s => y s x) yt t)
    (hyspace : HasFDerivAt (y t) Dy x) (hχ : DifferentiableAt ℝ χ x)
    (hℓ : HasDerivAt ℓ (ℓ' t) t)
    (heq : yt + Dy (U t x) + A t x (y t x) = h t x) :
    deriv (fun s => correctedField y χ ℓ s x) t +
      fderiv ℝ (correctedField y χ ℓ t) x (U t x) +
      A t x (correctedField y χ ℓ t x) = correctedControl h χ ℓ ℓ' U A t x := by
  rw [(correctedField_hasDerivAt y χ ℓ t x yt (ℓ' t) hytime hℓ).deriv,
    (correctedField_hasFDerivAt y χ ℓ t x Dy hyspace hχ).fderiv]
  simp only [correctedField, correctedControl, add_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  calc
    _ = (yt + Dy (U t x) + A t x (y t x)) + χ x • ℓ' t +
        (fderiv ℝ χ x (U t x)) • ℓ t + χ x • A t x (ℓ t) := by abel
    _ = _ := by rw [heq]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem correctedField_eq_of_defect_zero (y : ℝ → E → V) (χ : E → ℝ)
    (ℓ : ℝ → V) (t : ℝ) (hℓ : ℓ t = 0) (x : E) :
    correctedField y χ ℓ t x = y t x := by
  simp only [correctedField, hℓ, smul_zero, add_zero]

omit [NormedSpace ℝ E] in
theorem correctedField_eq_outside (y : ℝ → E → V) (χ : E → ℝ)
    (ℓ : ℝ → V) (t : ℝ) (x : E) (hx : x ∉ tsupport χ) :
    correctedField y χ ℓ t x = y t x := by
  simp only [correctedField, image_eq_zero_of_notMem_tsupport hx, zero_smul, add_zero]

/-- Both the bump and its genuine derivative vanish off its closed support. -/
theorem correctedControl_eq_outside (h : ℝ → E → V) (χ : E → ℝ) (ℓ ℓ' : ℝ → V)
    (U : ℝ → E → E) (A : ℝ → E → V →L[ℝ] V) (t : ℝ) (x : E)
    (hx : x ∉ tsupport χ) : correctedControl h χ ℓ ℓ' U A t x = h t x := by
  simp only [correctedControl, image_eq_zero_of_notMem_tsupport hx,
    fderiv_of_notMem_tsupport ℝ hx, zero_apply, zero_smul, add_zero]

theorem correctedControl_support_subset (h : ℝ → E → V) (χ : E → ℝ) (ℓ ℓ' : ℝ → V)
    (U : ℝ → E → E) (A : ℝ → E → V →L[ℝ] V) (t : ℝ) :
    Function.support (correctedControl h χ ℓ ℓ' U A t) ⊆
      Function.support (h t) ∪ tsupport χ := by
  intro x hx
  by_contra hnot
  have hχ : x ∉ tsupport χ := fun hc => hnot (Or.inr hc)
  have hh : h t x = 0 := by
    by_contra hz
    exact hnot (Or.inl hz)
  exact hx ((correctedControl_eq_outside h χ ℓ ℓ' U A t x hχ).trans hh)

theorem correctedControl_tsupport_subset (h : ℝ → E → V) (χ : E → ℝ) (ℓ ℓ' : ℝ → V)
    (U : ℝ → E → E) (A : ℝ → E → V →L[ℝ] V) (t : ℝ) :
    tsupport (correctedControl h χ ℓ ℓ' U A t) ⊆ tsupport (h t) ∪ tsupport χ := by
  apply closure_minimal _ (isClosed_closure.union isClosed_closure)
  exact (correctedControl_support_subset h χ ℓ ℓ' U A t).trans
    (union_subset_union (subset_closure) (Subset.rfl))

end LocalCorrection

section ActualMean

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V]

/-- The genuine Bochner integral of the uncorrected field determines the defect. -/
def meanDefect (μ : Measure X) (y : ℝ → X → V) (m : V) (t : ℝ) : V :=
  m - ∫ x, y t x ∂μ

omit [CompleteSpace V] in
theorem meanDefect_eq_zero (μ : Measure X) (y : ℝ → X → V) (m : V) (t : ℝ)
    (hm : (∫ x, y t x ∂μ) = m) : meanDefect μ y m t = 0 := by
  simp only [meanDefect, hm, sub_self]

/-- The localized corrected field has exactly the prescribed mean. -/
theorem integral_correctedField [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure X) (y : ℝ → X → V) (χ : X → ℝ) (m : V) (t : ℝ)
    (hy : Integrable (y t) μ) (hχint : Integrable χ μ) (hχ : (∫ x, χ x ∂μ) = 1) :
    (∫ x, correctedField y χ (meanDefect μ y m) t x ∂μ) = m :=
  FlowAnalysis.Mean.integral_mean_correction (y t) χ hy hχint hχ m

omit [CompleteSpace V] in
theorem mean_correctedField_eq_at_endpoint [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure X) (y : ℝ → X → V) (χ : X → ℝ) (m : V) (t : ℝ)
    (hm : (∫ x, y t x ∂μ) = m) (x : X) :
    correctedField y χ (meanDefect μ y m) t x = y t x :=
  correctedField_eq_of_defect_zero y χ (meanDefect μ y m) t
    (meanDefect_eq_zero μ y m t hm) x

end ActualMean

section PeriodicMeanDerivative

open FlowAnalysis.PeriodicMomentum

/-- The true Jacobian action, in the two Cartesian coordinates. -/
def jacobianAction {L : ℝ} (U Y : Fin 2 → PeriodicC1 L) (i : Fin 2) (z : Plane) : ℝ :=
  (U i).dx z * (Y 0).value z + (U i).dy z * (Y 1).value z

theorem continuous_jacobianAction {L : ℝ} (U Y : Fin 2 → PeriodicC1 L) (i : Fin 2) :
    Continuous (jacobianAction U Y i) :=
  ((U i).continuous_dx.mul (Y 0).continuous_value).add
    ((U i).continuous_dy.mul (Y 1).continuous_value)

/-- Integrating the raw vector transport equation eliminates actual spatial
derivatives of the transported field using periodic divergence cancellation. -/
theorem integrated_transport_component {L : ℝ} (hL : 0 ≤ L)
    (U Y : Fin 2 → PeriodicC1 L) (i : Fin 2) (yt h : Plane → ℝ)
    (hyt : Continuous yt)
    (hdiv : ∀ z, (U 0).dx z + (U 1).dy z = 0)
    (heq : ∀ z, yt z + ((U 0).value z * (Y i).dx z +
      (U 1).value z * (Y i).dy z) + jacobianAction U Y i z = h z) :
    cellIntegral L yt = cellIntegral L h - cellIntegral L (jacobianAction U Y i) := by
  have ha : Continuous (fun z => (U 0).value z * (Y i).dx z +
      (U 1).value z * (Y i).dy z) :=
    ((U 0).continuous_value.mul (Y i).continuous_dx).add
      ((U 1).continuous_value.mul (Y i).continuous_dy)
  have hi := congrArg (cellIntegral L) (funext heq)
  rw [cellIntegral_add L _ _ (hyt.fun_add ha) (continuous_jacobianAction U Y i),
    cellIntegral_add L _ _ hyt ha, advection_integral_zero hL (U 0) (U 1) (Y i) hdiv,
    add_zero] at hi
  linarith

/-- The componentwise defect uses actual spatial Lebesgue integrals. -/
def periodicMeanDefect (L : ℝ) (Y : ℝ → Fin 2 → PeriodicC1 L) (m : Fin 2 → ℝ)
    (t : ℝ) : Fin 2 → ℝ := fun i => m i - cellIntegral L (Y t i).value

/-- Compatibility of the component representation with the genuine
vector-valued Bochner integral used by the normalized bump correction. -/
theorem periodicMeanDefect_eq_meanDefect (L : ℝ) (Y : ℝ → Fin 2 → PeriodicC1 L)
    (m : Fin 2 → ℝ) (t : ℝ) :
    periodicMeanDefect L Y m t =
      meanDefect (cellMeasure L) (fun s z i => (Y s i).value z) m t := by
  funext i
  have hi := MeasureTheory.eval_integral
    (fun j => continuous_integrable_cell L (Y t j).value (Y t j).continuous_value) i
  simp only [periodicMeanDefect, meanDefect, Pi.sub_apply, cellIntegral, hi]

/-- This is the mean-defect derivative formula, proved using
actual differentiation under the integral and actual advection cancellation.
The right side contains `h`, `DU`, and `Y`, but no spatial derivative of `Y`. -/
theorem periodicMeanDefect_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) {L : ℝ} (hL : 0 ≤ L)
    (Y U : ℝ → Fin 2 → PeriodicC1 L) (yt h : ℝ → Fin 2 → Plane → ℝ)
    (m : Fin 2 → ℝ) (t : ℝ) (ht : t ∈ J)
    (hyt : ∀ i, ContinuousOn (fun q : ℝ × Plane => yt q.1 i q.2) (J ×ˢ univ))
    (hd : ∀ s ∈ J, ∀ i z, HasDerivAt (fun a => (Y a i).value z) (yt s i z) s)
    (hdiv : ∀ z, (U t 0).dx z + (U t 1).dy z = 0)
    (heq : ∀ i z, yt t i z + ((U t 0).value z * (Y t i).dx z +
      (U t 1).value z * (Y t i).dy z) + jacobianAction (U t) (Y t) i z = h t i z) :
    HasDerivAt (periodicMeanDefect L Y m)
      (fun i => -cellIntegral L (h t i) + cellIntegral L (jacobianAction (U t) (Y t) i)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hi := hasDerivAt_cellIntegral hJ L t ht (fun s => (Y s i).value)
    (fun s => yt s i) (fun s _ => (Y s i).continuous_value) (hyt i)
    (fun s hs z => hd s hs i z)
  have hcont : Continuous (yt t i) := (hyt i).comp_continuous
    (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ z⟩)
  have hb := integrated_transport_component hL (U t) (Y t) i (yt t i) (h t i)
    hcont hdiv (heq i)
  have hr := (hasDerivAt_const t (m i)).sub hi
  unfold periodicMeanDefect
  convert hr using 1
  rw [hb]
  ring

/-- A Cartesian pressure-gradient component, with its genuine periodic
derivatives supplied by `PeriodicC1`. -/
def pressureGradientComponent {L : ℝ} (p : PeriodicC1 L) (i : Fin 2) : Plane → ℝ :=
  if i = 0 then p.dx else p.dy

theorem continuous_pressureGradientComponent {L : ℝ} (p : PeriodicC1 L) (i : Fin 2) :
    Continuous (pressureGradientComponent p i) := by
  unfold pressureGradientComponent
  split_ifs
  · exact p.continuous_dx
  · exact p.continuous_dy

theorem pressureGradientComponent_integral_zero {L : ℝ} (hL : 0 ≤ L)
    (p : PeriodicC1 L) (i : Fin 2) : cellIntegral L (pressureGradientComponent p i) = 0 := by
  unfold pressureGradientComponent
  split_ifs
  · exact p.integral_dx_zero hL
  · exact p.integral_dy_zero hL

/-- Subtracting a genuine periodic gradient preserves the actual component
integral.  This is the mean-preservation part of the Helmholtz correction. -/
theorem gradient_subtraction_preserves_mean {L : ℝ} (hL : 0 ≤ L)
    (y : Plane → ℝ) (hy : Continuous y) (p : PeriodicC1 L) (i : Fin 2) :
    cellIntegral L (fun z => y z - pressureGradientComponent p i z) = cellIntegral L y := by
  rw [cellIntegral_sub L _ _ hy (continuous_pressureGradientComponent p i),
    pressureGradientComponent_integral_zero hL p i, sub_zero]

/-- The raw field, normalized localized correction, and periodic gradient
subtraction have the prescribed mean, by a single explicit integral formula.
When this field is identified with the projected field, it supplies the
constant-mean premise in the final physical-force theorem below. -/
theorem corrected_projection_component_mean {L : ℝ} (hL : 0 ≤ L)
    (y χ : Plane → ℝ) (hy : Continuous y) (hχ : Continuous χ)
    (hχint : cellIntegral L χ = 1) (m : ℝ) (p : PeriodicC1 L) (i : Fin 2) :
    cellIntegral L (fun z => y z + χ z * (m - cellIntegral L y) -
      pressureGradientComponent p i z) = m := by
  rw [gradient_subtraction_preserves_mean hL _
    (hy.fun_add (hχ.fun_mul continuous_const)) p i]
  simpa only [cellIntegral, smul_eq_mul] using
    FlowAnalysis.Mean.integral_mean_correction y χ
      (continuous_integrable_cell L y hy) (continuous_integrable_cell L χ hχ) hχint m

/-- With a solenoidal transported field `Z`, the other transport term
`DU · Z = (Z · ∇)U` has zero integral as well. -/
theorem jacobianAction_integral_zero {L : ℝ} (hL : 0 ≤ L)
    (U Z : Fin 2 → PeriodicC1 L) (i : Fin 2)
    (hdivZ : ∀ z, (Z 0).dx z + (Z 1).dy z = 0) :
    cellIntegral L (jacobianAction U Z i) = 0 := by
  unfold jacobianAction
  simpa only [mul_comm] using
    advection_integral_zero hL (Z 0) (Z 1) (U i) hdivZ

/-- The integral of the physical linearized force equals the integral of the
actual time derivative, once both vector fields are divergence free.
No zero-integral property of the force is presumed. -/
theorem integrated_linearized_component_balance {L : ℝ} (hL : 0 ≤ L)
    (U Z : Fin 2 → PeriodicC1 L) (p : PeriodicC1 L) (i : Fin 2)
    (zt f : Plane → ℝ) (hzt : Continuous zt)
    (hdivU : ∀ z, (U 0).dx z + (U 1).dy z = 0)
    (hdivZ : ∀ z, (Z 0).dx z + (Z 1).dy z = 0)
    (heq : ∀ z, zt z + ((U 0).value z * (Z i).dx z +
      (U 1).value z * (Z i).dy z) + jacobianAction U Z i z +
      pressureGradientComponent p i z = f z) :
    cellIntegral L zt = cellIntegral L f := by
  have ha : Continuous (fun z => (U 0).value z * (Z i).dx z +
      (U 1).value z * (Z i).dy z) :=
    ((U 0).continuous_value.mul (Z i).continuous_dx).add
      ((U 1).continuous_value.mul (Z i).continuous_dy)
  have hj := continuous_jacobianAction U Z i
  have hi := congrArg (cellIntegral L) (funext heq)
  rw [cellIntegral_add L _ _ ((hzt.fun_add ha).fun_add hj)
      (continuous_pressureGradientComponent p i),
    cellIntegral_add L _ _ (hzt.fun_add ha) hj,
    cellIntegral_add L _ _ hzt ha,
    advection_integral_zero hL (U 0) (U 1) (Z i) hdivU,
    jacobianAction_integral_zero hL U Z i hdivZ,
    pressureGradientComponent_integral_zero hL p i,
    add_zero, add_zero, add_zero] at hi
  exact hi

/-- A genuine differential mean balance for the physical linearized equation.
The vector fields are classical periodic representatives, not abstract maps
equipped with a postulated momentum identity. -/
theorem linearized_momentum_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) {L : ℝ} (hL : 0 ≤ L)
    (Z U : ℝ → Fin 2 → PeriodicC1 L) (p : ℝ → PeriodicC1 L)
    (zt f : ℝ → Fin 2 → Plane → ℝ) (t : ℝ) (ht : t ∈ J) (i : Fin 2)
    (hzt : ContinuousOn (fun q : ℝ × Plane => zt q.1 i q.2) (J ×ˢ univ))
    (hd : ∀ s ∈ J, ∀ z, HasDerivAt (fun a => (Z a i).value z) (zt s i z) s)
    (hdivU : ∀ z, (U t 0).dx z + (U t 1).dy z = 0)
    (hdivZ : ∀ z, (Z t 0).dx z + (Z t 1).dy z = 0)
    (heq : ∀ z, zt t i z + ((U t 0).value z * (Z t i).dx z +
      (U t 1).value z * (Z t i).dy z) + jacobianAction (U t) (Z t) i z +
      pressureGradientComponent (p t) i z = f t i z) :
    HasDerivAt (fun s => cellIntegral L (Z s i).value) (cellIntegral L (f t i)) t := by
  have hcont : Continuous (zt t i) := hzt.comp_continuous
    (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ z⟩)
  have hb := integrated_linearized_component_balance hL (U t) (Z t) (p t) i
    (zt t i) (f t i) hcont hdivU hdivZ heq
  rw [← hb]
  exact hasDerivAt_cellIntegral hJ L t ht (fun s => (Z s i).value) (fun s => zt s i)
    (fun s _ => (Z s i).continuous_value) hzt hd

/-- Constant actual mean implies zero total physical force.  This is the last
mean step of the construction, conditional only on the explicitly displayed
classical linearized equation, regularity, and divergence constraints. -/
theorem linearized_force_integral_zero_of_constant_mean
    {J : Set ℝ} (hJ : IsOpen J) {L : ℝ} (hL : 0 ≤ L)
    (Z U : ℝ → Fin 2 → PeriodicC1 L) (p : ℝ → PeriodicC1 L)
    (zt f : ℝ → Fin 2 → Plane → ℝ) (m : ℝ) (t : ℝ) (ht : t ∈ J) (i : Fin 2)
    (hzt : ContinuousOn (fun q : ℝ × Plane => zt q.1 i q.2) (J ×ˢ univ))
    (hd : ∀ s ∈ J, ∀ z, HasDerivAt (fun a => (Z a i).value z) (zt s i z) s)
    (hdivU : ∀ z, (U t 0).dx z + (U t 1).dy z = 0)
    (hdivZ : ∀ z, (Z t 0).dx z + (Z t 1).dy z = 0)
    (heq : ∀ z, zt t i z + ((U t 0).value z * (Z t i).dx z +
      (U t 1).value z * (Z t i).dy z) + jacobianAction (U t) (Z t) i z +
      pressureGradientComponent (p t) i z = f t i z)
    (hmean : ∀ s ∈ J, cellIntegral L (Z s i).value = m) :
    cellIntegral L (f t i) = 0 := by
  have hm := linearized_momentum_hasDerivAt hJ hL Z U p zt f t ht i hzt hd hdivU hdivZ heq
  have hJnear : ∀ᶠ s in 𝓝 t, s ∈ J := hJ.mem_nhds ht
  have hz : HasDerivAt (fun s => cellIntegral L (Z s i).value) 0 t :=
    (hasDerivAt_const t m).congr_of_eventuallyEq
      (hJnear.mono (fun s hs => hmean s hs))
  exact hm.unique hz

end PeriodicMeanDerivative

end

end FlowAnalysis.CharacteristicMean
