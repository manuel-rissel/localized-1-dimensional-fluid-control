module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Source

/-! # Propagation and Duhamel's formula along the moving flow -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

open SmoothFlow
variable {Z : VectorField (ℝ × Plane)} {Y : Motion Ω} {W : Data Ω}

def carry (Z : VectorField (ℝ × Plane)) (s : ℝ) (hf : ContDiff ℝ ∞ f) : Packet where
  f t x := f (motionMap Z s t x)
  smooth := hf.comp (WallFlow.smooth_map Z s)

theorem smooth_path (Z : VectorField (ℝ × Plane)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × Plane => motionMap Z p.1 p.2.1 p.2.2) :=
  ((flow_contDiff Z).comp ((contDiff_fst.sub contDiff_snd.fst).prodMk contDiff_snd)).snd

theorem along_smooth (Z : VectorField (ℝ × Plane)) (P : Packet) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × Plane => P.f p.1 (motionMap Z p.1 p.2.1 p.2.2)) :=
  P.smooth.comp (contDiff_fst.prodMk (smooth_path Z))

theorem along_continuous (Z : VectorField (ℝ × Plane)) (P : Packet) (t : ℝ) (x : Plane) :
    Continuous (fun r => P.f r (motionMap Z r t x)) :=
  (along_smooth Z P).continuous.comp (continuous_id.prodMk (continuous_const (y := (t,x))))

/-- Inhomogeneous propagation, with zero initial value at time `s`. -/
def duhamel (Z : VectorField (ℝ × Plane)) (s : ℝ) (P : Packet) : Packet where
  f t x := ∫ r in s..t, P.f r (motionMap Z r t x)
  smooth := by
    have hp := FlowAnalysis.SmoothParametricIntegral.contDiff_infty_primitive _ (along_smooth Z P)
    have hi := (hp.comp (contDiff_fst.prodMk contDiff_id)).sub
      (hp.comp ((contDiff_const (c := s)).prodMk contDiff_id))
    convert hi using 1
    funext p
    have hc := along_continuous Z P p.1 p.2
    exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 p.1)
      (hc.intervalIntegrable 0 s)).symm

def material (Z : VectorField (ℝ × Plane)) (P : Packet) (t : ℝ) (x : Plane) :=
  dt P.f t x + fderiv ℝ (P.f t) x (Z.value (t,x)).2

theorem material_along (Z : VectorField (ℝ × Plane)) (P : Packet) (t : ℝ) (x : Plane) :
    HasDerivAt (fun u : ℝ => P.f u (motionMap Z u t x)) (material Z P t x) t := by
  have h := (P.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (motion_tangent (Z := Z) (t := t) (x := x)))
  change HasDerivAt (fun u : ℝ => P.f u (motionMap Z u t x))
    (fderiv ℝ (Function.uncurry P.f) (t,motionMap Z t t x) (1,(Z.value (t,x)).2)) t at h
  rw [motion_identity,split_derivative P.smooth] at h
  exact h

theorem carry_material (hz : ∀ p, (Z.value p).1 = 1) (s : ℝ) (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (x : Plane) : material Z (carry Z s hf) t x = 0 := by
  apply (material_along Z _ t x).unique
  simpa only [carry,motion_comp hz] using hasDerivAt_const t (f (motionMap Z s t x))

theorem duhamel_material (hz : ∀ p, (Z.value p).1 = 1) (s : ℝ) (P : Packet)
    (t : ℝ) (x : Plane) : material Z (duhamel Z s P) t x = P.f t x := by
  apply (material_along Z _ t x).unique
  have hc := along_continuous Z P t x
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  simpa only [duhamel,motion_comp hz,motion_identity] using h

end Planar.Interior.SmoothReturn
