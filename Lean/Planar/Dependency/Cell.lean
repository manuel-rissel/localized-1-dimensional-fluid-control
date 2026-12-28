module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Convection
public import ControlFoundations.Profiles
public import ControlFoundations.ActuatorFormula

/-!
# The same profile in the unit-period chart

The physical cutoff in the exponential depends on actual distance.
The coefficients rho include the 2π conversion of both core radii,
the outer radii and the running distance. The seed coefficient is
already dimensionless. After periodization these fields give exactly
the two summands used for the single input on the torus.
-/
@[expose] public noncomputable section
namespace Planar.Dependency
open LocalizedBoundary.Spatial FlowAnalysis
open PeriodicVortices (periodizeVector)
open CoreProfileExpansion (periodizeVector_add)
open TranslatedInteractions (translate periodizeVector_translate)
open ControlFoundations
open ControlFoundations.Registry (period period_pos)
open ControlFoundations.RadialCutoffs (rho rho_contDiff largeV largeV_hasCompactSupport)
set_option maxHeartbeats 1500000

def cellOuter (a : ℝ) := Profile.atCentre (rho true (a/2)) 0
def cellMiddle (a : ℝ) := Profile.atCentre (rho false (a/50)) (Profile.c a)
def cell (a : ℝ) := cellOuter a + cellMiddle a + seed a

private theorem outer_eq (a : ℝ) : cellOuter a = largeV true (a/2) 0 0 := by
  funext x
  simp only [cellOuter,Profile.atCentre,Profile.spin,Profile.sq,largeV,
    neg_zero,add_zero,sub_zero]

private theorem middle_eq (a : ℝ) : cellMiddle a =
    largeV false (a/50) (ActuatorFormula.c a).1 (ActuatorFormula.c a).2 := by
  funext x
  simp only [cellMiddle,Profile.atCentre,Profile.spin,Profile.sq,largeV,← sub_eq_add_neg,
    Prod.fst_sub,Prod.snd_sub]
  rfl

private theorem seed_eq (a : ℝ) :
    seed a = translate (ActuatorFormula.d a) (Cutoff.smallW (a/1000)) := by
  funext x
  rw [seed,Profile.atCentre,← sub_eq_add_neg]
  rfl

variable {a : ℝ}

/-- Open the chart into the physical plane. This is equality of the actual
fields, with simultaneous scaling of velocities, centres and radius. -/
theorem cell_physical (ha : 0 < a) (z x : Plane) :
    period • translate z (cell a) x =
      Profile.raw (period*a) (period • z) (period • x) := by
  rw [raw_translate,← smul_sub,raw_sum,cell,outer_eq,middle_eq,seed_eq,translate]
  simp only [Pi.add_apply,translate,smul_add,ActuatorFormula.outer,ActuatorFormula.medium,
    ActuatorFormula.seed ha,ActuatorFormula.scale_c,ActuatorFormula.scale_d]
  have hp : 0 < period*a/1000 := by have := period_pos; positivity
  have hs (v : Plane) : 0 ≤ v.1^2+v.2^2 := by positivity
  simp only [outer,middle,seed,Profile.atCentre,← sub_eq_add_neg,sub_zero,Profile.spin,
    Profile.sq,Profile.coreCut,ActuatorFormula.A,ActuatorFormula.M,ActuatorFormula.H,
    ActuatorFormula.spin,ActuatorFormula.radius,Real.sq_sqrt (hs _),
    Cutoff.seedCoefficient_formula hp]
  rfl

/-- Exact equality with the periodized and translated profiles used to
form `ScalarForcing.field`, before the physical velocity rescaling. -/
theorem cell_periodic (ha : 0 < a) (z : Plane) :
    periodizeVector 1 (translate z (cell a)) =
      (PhysicalTranslation.translate z (Profiles.profile ha 0) +
       PhysicalTranslation.translate z (Profiles.profile ha 1)).val := by
  have hA : HasCompactSupport (cellOuter a) := by
    rw [outer_eq]
    exact largeV_hasCompactSupport _ (by positivity) _ _
  have hM : HasCompactSupport (cellMiddle a) := by
    rw [middle_eq]
    exact largeV_hasCompactSupport _ (by positivity) _ _
  have hC : HasCompactSupport (seed a) := by
    rw [seed_eq]
    exact (Cutoff.smallW_hasCompactSupport (by positivity : 0 < a/1000)).comp_homeomorph
      (Homeomorph.subRight _)
  have hadd {v w : Plane → Plane} (hv : HasCompactSupport v) (hw : HasCompactSupport w) :
      periodizeVector 1 (v+w) = periodizeVector 1 v + periodizeVector 1 w :=
    periodizeVector_add zero_lt_one hv hw
  rw [periodizeVector_translate,cell,add_assoc,hadd hA (hM.add hC),hadd hM hC,
    outer_eq,middle_eq,seed_eq]
  rfl

end Planar.Dependency
