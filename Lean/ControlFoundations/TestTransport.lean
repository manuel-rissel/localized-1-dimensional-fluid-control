module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Momentum
public import FlowAnalysis.PeriodEnergyBalance
public import FlowAnalysis.PhysicalEnergy

/-!
# Integration by parts in the nonlinear term

Polarization of the transport energy identity gives skew-adjointness
for smooth vector fields on the physical torus. In the weak equation
both derivatives of the test field are interpreted through its periodic
lift, and each component of the velocity is an actual L² class.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TestTransport

open Set MeasureTheory FlowAnalysis Registry
open PeriodControl (transportField pullback_transport_rescale divergence_normalize)

abbrev Field := PeriodGeometry.Field period
abbrev Q := PeriodGeometry.quotient period_pos
abbrev S := PeriodL2.smooth period_pos

attribute [local irreducible] TorusSobolev.HasOrder

private theorem smooth_add (u v : Field) : S (u+v) = S u + S v := by
  apply (PeriodL2.pullback period_pos).injective
  rw [map_add, PeriodL2.pullback_smooth period_pos _ 0,
    PeriodL2.pullback_smooth period_pos _ 0, PeriodL2.pullback_smooth period_pos _ 0, map_add]
  rfl

private theorem cancel_rescale (u v : RealSmoothSobolev.SmoothField)
    (hu : ∀ p, PhysicalStress.divergence (u : Plane → Plane) p = 0) :
    inner ℂ (S (transportField (PeriodGeometry.rescale period_pos u)
      (PeriodGeometry.rescale period_pos v))) (S (PeriodGeometry.rescale period_pos v)) = 0 := by
  rw [← (PeriodL2.pullback period_pos).inner_map_map,
    PeriodL2.pullback_smooth period_pos _ 0, PeriodL2.pullback_smooth period_pos _ 0]
  change inner ℂ (RealSmoothSobolev.realize 0
      (PeriodGeometry.pullback period_pos (transportField (PeriodGeometry.rescale period_pos u)
        (PeriodGeometry.rescale period_pos v)))).val
      (RealSmoothSobolev.realize 0 (PeriodGeometry.pullback period_pos
        (PeriodGeometry.rescale period_pos v))).val = 0
  rw [pullback_transport_rescale, PeriodGeometry.pullback_rescale, map_smul, map_smul]
  have h : inner ℂ (RealSmoothSobolev.realize 0 (PhysicalTranslatedControl.transportField u v)).val
      (RealSmoothSobolev.realize 0 v).val = 0 :=
    PhysicalEnergy.transport_inner_zero u v (RealSmoothSobolev.smooth u)
      (RealSmoothSobolev.smooth v) (RealSmoothSobolev.periodic u)
      (RealSmoothSobolev.periodic v) hu
  change inner ℂ (period • (RealSmoothSobolev.realize 0
    (PhysicalTranslatedControl.transportField u v)).val)
    (period • (RealSmoothSobolev.realize 0 v).val) = 0
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right, h,
    mul_zero,mul_zero]

private theorem cancel (u v : Field)
    (hu : ∀ p, PhysicalStress.divergence (u : Plane → Plane) p = 0) :
    inner ℂ (S (transportField u v)) (S v) = 0 := by
  have h := cancel_rescale ((PeriodGeometry.rescale period_pos).symm u)
    ((PeriodGeometry.rescale period_pos).symm v)
    (fun p => (divergence_normalize period_pos u p).trans (hu _))
  rwa [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h

theorem skew (u v w : Field)
    (hu : ∀ p, PhysicalStress.divergence (u : Plane → Plane) p = 0) :
    pairing (S (transportField u v)) (S w) = -pairing (S (transportField u w)) (S v) := by
  have h := cancel u (v+w) hu
  have he : transportField u (v+w) = transportField u v + transportField u w :=
    Subtype.ext (funext (PhysicalQuadratic.transport_add_right
      ((PeriodGeometry.smooth v).differentiable (by simp))
      ((PeriodGeometry.smooth w).differentiable (by simp))))
  rw [he, smooth_add, smooth_add, inner_add_left, inner_add_right, inner_add_right,
    cancel u v hu, cancel u w hu,zero_add,add_zero] at h
  exact congrArg Complex.re (eq_neg_of_add_eq_zero_left h)

def coord (u : Field) (i : Fin 2) (q : Torus) : ℝ := component (Q u q) i

theorem coord_continuous (u : Field) (i : Fin 2) : Continuous (coord u i) := by
  fin_cases i
  · exact (Q u).continuous.fst
  · exact (Q u).continuous.snd

theorem coord_ae (u : Field) (i : Fin 2) :
    (fun q => S u i q) =ᵐ[haar] (fun q => (coord u i q : ℂ)) := by
  filter_upwards [PeriodL2.ofContinuous_component_ae period_pos
    (PeriodFourier.vectorQuotient period_pos u) i] with q hq
  apply hq.trans
  obtain ⟨x,rfl⟩ := PeriodGeometry.toTorus_surjective period q
  unfold coord Q
  rw [PeriodGeometry.quotient_toTorus, PeriodFourier.vectorQuotient_toTorus]
  fin_cases i <;> rfl

theorem pairing_smooth (u v : Field) :
    pairing (S u) (S v) = ∑ i, ∫ q, coord u i q * coord v i q ∂haar := by
  have hi : inner ℂ (S u) (S v) =
      ((∑ i, ∫ q, coord u i q * coord v i q ∂haar : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [coord_ae u i,coord_ae v i] with q hu hv
    rw [hu,hv]
    simp [RCLike.inner_apply,mul_comm]
  exact (congrArg Complex.re hi).trans (Complex.ofReal_re _)

theorem coord_rep (u : Field) (i : Fin 2) (q : Torus) :
    coord u i q = component ((u : Plane → Plane) (representative q)) i := by
  have h : toTorus (representative q) = q := by
    funext j
    fin_cases j <;> exact Quotient.out_eq _
  have he : Q u q = (u : Plane → Plane) (representative q) :=
    (congrArg (Q u) h.symm).trans
      (PeriodGeometry.quotient_toTorus period_pos u (representative q))
  rw [coord, he]

open PeriodEnergyBalance (coordinateField)

private theorem coord_transport (u v : Field) (i : Fin 2) (q : Torus) :
    coord (transportField u v) i q =
      ∑ j : Fin 2, coord u j q * coord (coordinateField v j) i q := by
  let x := representative q
  have he : (u : Plane → Plane) x =
      ((u : Plane → Plane) x).1 • ((1,0) : Plane) + ((u : Plane → Plane) x).2 • ((0,1) : Plane) :=
    by ext <;> simp
  simp only [coord_rep, Fin.sum_univ_two, PeriodEnergyBalance.coordinateField_apply]
  change component (fderiv ℝ (v : Plane → Plane) x ((u : Plane → Plane) x)) i = _
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  fin_cases i <;> rfl

private theorem transport_integral (u v : Field) :
    Registry.transport (S u) (Q v) = Registry.pairing (S (transportField u v)) (S u) := by
  have hl : lift (Q v) = (v : Plane → Plane) := by
    funext x
    exact PeriodGeometry.quotient_toTorus period_pos v x
  unfold Registry.transport
  rw [pairing_smooth, hl]
  apply Finset.sum_congr rfl
  intro i _
  let f : Fin 2 → Torus → ℝ := fun j q =>
    coord u i q * coord u j q * coord (coordinateField v j) i q
  have hf : ∀ j, Integrable (f j) haar := by
    intro j
    have hc : Continuous (f j) := ((coord_continuous u i).mul (coord_continuous u j)).mul
      (coord_continuous (coordinateField v j) i)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (fun q => coord (transportField u v) i q * coord u i q) =
      fun q => ∑ j, f j q := by
    funext q
    rw [coord_transport, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    ring
  rw [he, integral_finsetSum _ (fun j _ => hf j)]
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [coord_ae u i, coord_ae u j] with q hi hj
  change (S u i q).re * (S u j q).re * component
    (fderiv ℝ (v : Plane → Plane) (representative q) (direction j)) i = _
  rw [hi,hj,Complex.ofReal_re,Complex.ofReal_re]
  unfold f
  rw [coord_rep (coordinateField v j)]
  rfl

/-- At any smooth state, the integrated nonlinear term against the
test velocity is minus the strong transport term paired with that test.
No solenoidality condition on the test is needed for this identity. -/
theorem identity (u v : PeriodGeometry.Field Registry.period)
    (hu : ∀ p, PhysicalStress.divergence (u : Plane → Plane) p = 0) :
    Registry.transport (PeriodL2.smooth Registry.period_pos u)
      (PeriodGeometry.quotient Registry.period_pos v) =
    -Registry.pairing (PeriodL2.smooth Registry.period_pos (PeriodControl.transportField u u))
      (PeriodL2.smooth Registry.period_pos v) :=
  (transport_integral u v).trans (skew u v u hu)

end ControlFoundations.TestTransport
