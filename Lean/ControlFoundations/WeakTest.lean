module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.EnergyClass
public import ControlFoundations.EnergyBridge

/-!
# Solenoidal testing on the physical torus

The Leray projection drops out in the pairing with a solenoidal
test velocity. The pairing itself is taken against the actual L²
state, so the identity applies also at the initial time.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.WeakTest

open Set MeasureTheory FlowAnalysis Registry PeriodRealSobolev
open PeriodWeakTimeIntegral PhysicalStress RealOrderPhysicalTrajectories
open PhysicalEnergyEvolution

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ
abbrev V := PeriodGeometry.Field period

def spatial (φ : C(Torus, Plane)) (hφ : IsSmooth φ) : V :=
  ⟨lift φ, hφ, fun p n => congrArg φ (PeriodGeometry.toTorus_shift period p n)⟩

theorem quotient_spatial (φ : C(Torus, Plane)) (hφ : IsSmooth φ) :
    PeriodGeometry.quotient period_pos (spatial φ hφ) = φ := by
  ext1 q
  obtain ⟨x,rfl⟩ := PeriodGeometry.toTorus_surjective period q
  rw [PeriodGeometry.quotient_toTorus]
  rfl

theorem toL2_spatial (φ : C(Torus, Plane)) (hφ : IsSmooth φ) :
    toL2 φ = PeriodL2.smooth period_pos (spatial φ hφ) :=
  (congrArg toL2 (quotient_spatial φ hφ).symm).trans (EnergyRegistry.toL2_quotient _)

theorem test_eq (φ : V) (z : Space period_pos ((0 : ℕ) : ℝ)) :
    testPair period_pos φ z = pairing z.val (PeriodL2.smooth period_pos φ) := by
  rw [testPair_apply,realize_underlying,real_inner_symm]
  rfl

theorem test_project (φ : V) (hd : ∀ p, PhysicalStress.divergence (φ : Plane → Plane) p = 0)
    (z : Space period_pos ((0 : ℕ) : ℝ)) :
    testPair period_pos φ (PeriodRoughTrajectories.projection period_pos ((0:ℕ):ℝ) z) =
    testPair period_pos φ z := by
  have hn : ∀ p, PhysicalStress.divergence ((PeriodGeometry.rescale period_pos).symm φ : Plane → Plane) p = 0 :=
    fun p => (PeriodControl.divergence_normalize period_pos φ p).trans (hd _)
  have hp : normalize period_pos ((0:ℕ):ℝ)
      (PeriodRoughTrajectories.projection period_pos ((0:ℕ):ℝ) z) =
      TorusSobolev.projection ((0:ℕ):ℝ) (normalize period_pos ((0:ℕ):ℝ) z) := by
    rw [PeriodRealSobolev.normalize_apply, PeriodRoughTrajectories.coordinate_projection, PeriodRealSobolev.normalize_apply]
    exact (((TorusSobolev.projection _).restrictScalars ℝ).map_smul _ _).symm
  rw [testPair_normalize, testPair_normalize period_pos φ z, hp]
  congr 1
  rw [RoughWeakTimeIntegral.testPair_apply,RoughWeakTimeIntegral.testPair_apply,
    TorusSobolev.projection_underlying, ← TorusFourier.leray_self_adjoint]
  let f := (PeriodGeometry.rescale period_pos).symm φ
  have hh : TorusFourier.leray (RealSmoothSobolev.realize 0 f).val =
      (RealSmoothSobolev.realize 0 f).val :=
    TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero f
      (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _) hn
  rw [hh]

end ControlFoundations.WeakTest
