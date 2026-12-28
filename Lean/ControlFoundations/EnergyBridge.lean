module

public import ControlFoundations.EnergyRegistry
public import ControlFoundations.Localized
public import FlowAnalysis.ConstructedStandardEvolution
public import FlowAnalysis.PeriodEnergySolution
public import ControlFoundations.SobolevNorm
public import FlowAnalysis.PeriodRoughPressure

/-! # Physical identities for periodic energy solutions

Adapted under Apache-2.0. See NOTICE for attribution.
The energy identities use the physical normalisation of the torus.
-/

@[expose] public section

noncomputable section
namespace ControlFoundations.EnergyRegistry
open FlowAnalysis MeasureTheory

abbrev Field := PeriodGeometry.Field period
abbrev quotient := PeriodGeometry.quotient period_pos

@[simp] theorem toTorus_representative (q : Torus) : toTorus (representative q) = q := by
  funext i
  fin_cases i <;> exact Quotient.out_eq _

@[simp] theorem lift_quotient (u : Field) : lift (quotient u) = (u : Plane → Plane) := by
  funext x
  exact PeriodGeometry.quotient_toTorus period_pos u x

@[simp] theorem quotient_representative (u : Field) (q : Torus) :
    quotient u q = (u : Plane → Plane) (representative q) := by
  rw [← PeriodGeometry.quotient_toTorus period_pos u (representative q)]
  exact congrArg (quotient u) (toTorus_representative q).symm

private theorem vectorQuotient_component (u : Field) (q : Torus) (i : Fin 2) :
    PeriodFourier.vectorQuotient period_pos u q i = (component (quotient u q) i : ℂ) := by
  obtain ⟨x, rfl⟩ := PeriodGeometry.toTorus_surjective period q
  rw [PeriodFourier.vectorQuotient_toTorus, PeriodGeometry.quotient_toTorus]
  fin_cases i <;> rfl

private theorem toL2_component_ae (u : C(Torus, Plane)) (i : Fin 2) :
    (fun q => toL2 u i q) =ᵐ[haar] (fun q => (component (u q) i : ℂ)) := by
  exact (⟨fun q => (component (u q) i : ℂ), by
    fin_cases i
    · exact Complex.continuous_ofReal.comp u.continuous.fst
    · exact Complex.continuous_ofReal.comp u.continuous.snd⟩ : C(Torus, ℂ)).coeFn_toAEEqFun haar

@[simp] theorem toL2_quotient (u : Field) : toL2 (quotient u) = PeriodL2.smooth period_pos u := by
  ext1 i
  apply Lp.ext
  filter_upwards [toL2_component_ae (quotient u) i,
    PeriodL2.ofContinuous_component_ae period_pos (PeriodFourier.vectorQuotient period_pos u) i]
    with q hq hu
  exact hq.trans ((vectorQuotient_component u q i).symm.trans hu.symm)

@[simp] theorem divergence_eq_physical (u : Plane → Plane) (x : Plane) :
    divergence u x = PhysicalStress.divergence u x := rfl
@[simp] theorem negativeLaplacian_eq_physical (u : Plane → Plane) (x : Plane) :
    negativeLaplacian u x = ViscousProfiles.negativeLaplacian u x := rfl
@[simp] theorem gradient_eq_physical (p : Plane → ℝ) (x : Plane) :
    gradient p x = PeriodicStationarity.planarGradient p x := rfl

@[simp] theorem scalarLift_pressure (u f : Field) :
    scalarLift (PeriodRoughPressure.pressureQuotient period_pos u f) =
      PeriodRoughPressure.pressure period_pos u f := by
  funext x
  exact PeriodRoughPressure.pressureQuotient_toTorus period_pos u f x

end ControlFoundations.EnergyRegistry
