module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Invariants
public import FlowAnalysis.PeriodicFlowTorusMeasure

/-! # Two-time transport on the physical torus for Y(t) = a(t) Z

The scalar amplitude is arbitrary and may change sign. The time
primitive is used in both directions. No flow or measure-preservation
hypothesis is supplied by the caller.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open PeriodicFlowTorus (torusFlow torusFlow_zero torusFlow_add torusFlow_continuous)
open scoped Interval Topology

variable {S : ℝ}
set_option maxHeartbeats 350000

structure Profile (S : ℝ) where
  time : 0 ≤ S
  Z : C(Torus, Plane)
  smooth : IsSmooth Z
  div : ∀ x, divergence (lift Z) x = 0
  a : ℝ → ℝ
  regular : ContDiffOn ℝ (⊤ : ℕ∞) a (Icc 0 S)

namespace Profile

variable (P : Profile S)

def Y (t : ℝ) : C(Torus, Plane) := P.a t • P.Z

theorem path : SmoothPath S P.Y :=
  (P.regular.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)).smul
    ((show ContDiff ℝ (⊤ : ℕ∞) (lift P.Z) from P.smooth).comp contDiff_snd).contDiffOn

def rate (t : ℝ) : ℝ := P.a (projIcc 0 S P.time t)

theorem continuous_rate : Continuous P.rate :=
  (P.regular.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc 0 S P.time t).property))

def primitive (t : ℝ) := ∫ r in (0:ℝ)..t, P.rate r

theorem derivative (t : ℝ) : HasDerivAt P.primitive (P.rate t) t :=
  intervalIntegral.integral_hasDerivAt_right (P.continuous_rate.intervalIntegrable 0 t)
    (P.continuous_rate.stronglyMeasurableAtFilter _ _) P.continuous_rate.continuousAt

theorem continuous_primitive : Continuous P.primitive :=
  continuous_iff_continuousAt.mpr fun t => (P.derivative t).continuousAt

def spatial : PeriodGeometry.Field period :=
  ⟨lift P.Z, P.smooth, fun p n => congrArg P.Z (PeriodGeometry.toTorus_shift period p n)⟩

def unitField : PeriodicForwardFlow.Field :=
  let v := (PeriodGeometry.rescale period_pos).symm P.spatial
  ⟨v, RealSmoothSobolev.smooth v, RealSmoothSobolev.periodic v⟩

theorem unit_div (p : Plane) : PhysicalStress.divergence P.unitField.value p = 0 := by
  have h := PeriodDifferential.divergence_rescale period_pos
    ((PeriodGeometry.rescale period_pos).symm P.spatial) (period • p)
  rw [LinearEquiv.apply_symm_apply, inv_smul_smul₀ period_pos.ne'] at h
  exact h.symm.trans (P.div _)

/-- The trajectory of a lifted particle, in physical coordinates. -/
def particle (s : ℝ) (x : Plane) (t : ℝ) : Plane :=
  period • PeriodicForwardFlow.flow P.unitField
    (P.primitive t - P.primitive s) (period⁻¹ • x)

theorem particle_initial (s : ℝ) (x : Plane) : P.particle s x s = x := by
  rw [particle, sub_self, PeriodicForwardFlow.flow_zero, smul_inv_smul₀ period_pos.ne']

theorem particle_derivative (s : ℝ) (x : Plane) (t : Time S) :
    HasDerivAt (P.particle s x) (lift (P.Y t) (P.particle s x t)) t := by
  let p := PeriodicForwardFlow.flow P.unitField
    (P.primitive t - P.primitive s) (period⁻¹ • x)
  have h := ((PeriodicForwardFlow.flow_hasDerivAt P.unitField
    (P.primitive t - P.primitive s) (period⁻¹ • x)).scomp (t : ℝ)
      ((P.derivative t).sub_const (P.primitive s))).const_smul period
  change HasDerivAt (P.particle s x)
    (period • (P.rate t • (period⁻¹ • lift P.Z (period • p)))) t at h
  rw [smul_comm period (P.rate t), smul_inv_smul₀ period_pos.ne',
    rate, projIcc_of_mem P.time t.property] at h
  exact h

def point (t s : Time S) (q : Torus) : Torus :=
  PeriodGeometry.torusScale period_pos
    (torusFlow P.unitField (P.primitive t - P.primitive s)
      ((PeriodGeometry.torusScale period_pos).symm q))

theorem point_lift (t s : Time S) (x : Plane) :
    P.point t s (toTorus x) = toTorus (P.particle s x t) := by
  change P.point t s (PeriodGeometry.toTorus period x) = _
  rw [point, PeriodGeometry.torusScale_symm_toTorus,
    PeriodicFlowTorus.torusFlow_toTorus, PeriodGeometry.torusScale_toTorus]
  rfl

theorem joint : Continuous (fun p : (Time S × Time S) × Torus =>
    P.point p.1.1 p.1.2 p.2) :=
  (PeriodGeometry.torusScale period_pos).continuous.comp
    ((torusFlow_continuous P.unitField).comp
      (((P.continuous_primitive.comp (continuous_subtype_val.comp continuous_fst.fst)).sub
        (P.continuous_primitive.comp (continuous_subtype_val.comp continuous_fst.snd))).prodMk
        ((PeriodGeometry.torusScale period_pos).symm.continuous.comp continuous_snd)))

theorem area (t s : Time S) : MeasurePreserving (P.point t s) haar haar :=
  (PeriodFourier.torusScale_measurePreserving period_pos).comp
    ((PeriodicFlowTorusMeasure.torusFlow_measurePreserving P.unitField P.unit_div
      (P.primitive t - P.primitive s)).comp (PeriodL2.inverse_measurePreserving period_pos))

theorem point_id (t : Time S) (q : Torus) : P.point t t q = q := by
  rw [point, sub_self, torusFlow_zero, Homeomorph.apply_symm_apply]

theorem point_compose (t r s : Time S) (q : Torus) :
    P.point t r (P.point r s q) = P.point t s q := by
  unfold point
  rw [Homeomorph.symm_apply_apply, ← torusFlow_add, sub_add_sub_cancel]

def family : C(Time S × Time S, C(Torus,Torus)) :=
  (⟨fun p => P.point p.1.1 p.1.2 p.2, P.joint⟩ :
    C((Time S × Time S) × Torus, Torus)).curry

/-- The actual area-preserving two-time flow with derivative along the
lift given in particle_derivative. -/
def flow : Flow S haar where
  time := P.time
  Φ := fun t s => P.family (t,s)
  joint := P.family.continuous
  area := P.area
  identity := P.point_id
  compose := P.point_compose

end Profile
end Planar.Linearised.Periodic
