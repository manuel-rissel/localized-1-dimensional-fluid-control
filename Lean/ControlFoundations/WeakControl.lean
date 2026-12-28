module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.WeakMomentum
public import ControlFoundations.SmoothObservables
public import ControlFoundations.PhysicalApproximation

/-! # Mean conservation and the physical force identity -/

@[expose] public section
noncomputable section
namespace ControlFoundations.WeakControl

open Set MeasureTheory FlowAnalysis Registry PeriodRealSobolev EnergyClass
open Momentum

attribute [local irreducible] TorusSobolev.HasOrder

/-- The space of constant velocities in the physical L² space. -/
def constants : Submodule ℝ L2 :=
  Submodule.span ℝ (Set.range fun i : Fin 2 => toL2 (constantField (direction i)))

theorem constant_projection {ν T : ℝ} {u₀ target : L2} {u : ℝ → L2}
    {ω : Set Torus} {g : Fin 2 → C(Torus,Plane)}
    (hg : Profiles ω g) (c : Fin 2 → ℝ → ℝ)
    (hu : Solution ν T u₀ (totalForce 0 g c) u)
    (hmean : mean target = mean u₀) (hT : 0 ≤ T) :
    SameProjection constants (u T) target := by
  intro e he
  have h : constants ≤ (observation (u T) - observation target).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change pairing (u T) (toL2 (constantField (direction i))) -
      pairing target (toL2 (constantField (direction i))) = 0
    rw [sub_eq_zero,pairing_coordinate,pairing_coordinate,hmean]
    have hm := coordinate_mean_balance hg c hu i T ⟨hT,le_rfl⟩
    simpa [mean] using hm
  exact sub_eq_zero.mp (show pairing (u T) e - pairing target e = 0 from h he)

theorem force_eq (g : Fin 2 → PeriodGeometry.Field period)
    (c : ℝ → Fin 2 → ℝ) (t : ℝ) :
    PeriodL2.smooth period_pos (∑ i, c t i • g i) =
      totalForce 0 (fun i => PeriodGeometry.quotient period_pos (g i)) (fun i s => c s i) t := by
  let G := fun i => PeriodGeometry.quotient period_pos (g i)
  have he : EnergyRegistry.forcing G c t =
      PeriodGeometry.quotient period_pos (∑ i, c t i • g i) := by
    ext1 q
    obtain ⟨x,rfl⟩ := PeriodGeometry.toTorus_surjective period q
    change (∑ i, c t i • G i : C(Torus,Plane)) (PeriodGeometry.toTorus period x) = _
    erw [PeriodGeometry.quotient_toTorus]
    simp [G]
  exact ((SmoothObservables.totalForce_zero G c t).trans
    ((congrArg EnergyRegistry.toL2 he).trans (EnergyRegistry.toL2_quotient _))).symm

end ControlFoundations.WeakControl
