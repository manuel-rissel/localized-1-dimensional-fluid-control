module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.InjectedVortexPath
public import FlowAnalysis.MixedLinearity

@[expose] public section

/-!
# Complete linearized return from an explicit autonomous solution curve

An actual smooth periodic physical family `w(s)` is embedded in the genuine
integer-order torus Sobolev space. Its autonomous homogeneous equation is an
explicit hypothesis on the parameter interval [-1,0]. No bounded generator
on H^m, no solution existence theorem, and no return endpoint are assumed.

The explicit return clock takes values in that interval, has derivative
equal to the return pulse, and returns exactly to zero. The chain rule
therefore produces a homogeneous return trajectory for the actual projected
mixed convection with the actual cutoff background. Adding the already
constructed injected vortex gives the full forced linearized equation and
the desired endpoint increment for the arbitrary supplied initial field.

The existence of the autonomous homogeneous curve remains a visible premise.
This file does not construct a nonlinear Navier--Stokes flow or prove its
singular pulse limit, and does not assert controllability or availability.
-/

noncomputable section

namespace FlowAnalysis.LinearizedReturn

open Set MeasureTheory TorusFourier TorusSobolev TorusSmooth
open SmoothSobolev SobolevLens TorusSolenoidal CoreTransportSobolev
open PeriodicCoreField ReturnClock InjectedVortexPath MixedLinearity
open scoped Topology

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The complete time-change never leaves the interval on which the
autonomous homogeneous solution is required. This holds for all real times. -/
theorem returnClock_mem_Icc (t : ℝ) : returnClock t ∈ Icc (-1 : ℝ) 0 := by
  have hout := outboundClock_mem_Icc t
  have hin := inboundClock_mem_Icc t
  constructor
  · change -1 ≤ -outboundClock t + inboundClock t
    linarith [hout.2, hin.1]
  · by_cases ht : t ≤ 3 / 4
    · rw [returnClock, inboundClock_eq_zero ht, add_zero]
      linarith [hout.1]
    · rw [returnClock, outboundClock_eq_one (by linarith)]
      linarith [hin.2]

variable (m : ℕ) (w : ℝ → Plane → Plane)
    (hw : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (w s))
    (hwp : ∀ s p n, w s (p + Periodization.shift 1 n) = w s p)

/-- The actual Sobolev realization of the supplied physical family. -/
def homogeneousCurve (s : ℝ) : Sobolev (m : ℝ) :=
  planarSobolev m (w s) (hw s) (hwp s)

/-- The actual full autonomous mixed operator on that family, with the
unscaled periodic core as its first input. -/
def autonomousInteraction {a : ℝ} (ha : 0 < a) (z : Plane) (s : ℝ) :
    Sobolev (m : ℝ) :=
  projectedMixed m (periodicCoreField a z) (w s)
    (periodicCoreField_contDiff ha z) (hw s)
    (periodicCoreField_periodic a z) (hwp s)

/-- The homogeneous return path follows the autonomous curve with the
explicit outbound-then-inbound parameter clock. -/
def homogeneousPath (t : ℝ) : Sobolev (m : ℝ) :=
  homogeneousCurve m w hw hwp (returnClock t)

/-- Its actual projected mixed convection with the physical time-dependent
background, before using the time-change identity. -/
def homogeneousInteraction {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    Sobolev (m : ℝ) :=
  projectedMixed m (physicalBackground a z t) (w (returnClock t))
    (physicalBackground_contDiff ha z t) (hw (returnClock t))
    (fun p n => physicalBackground_periodic a z p t n) (hwp (returnClock t))

theorem homogeneousInteraction_eq_smul {a : ℝ} (ha : 0 < a) (z : Plane) (t : ℝ) :
    homogeneousInteraction m w hw hwp ha z t =
      returnPulse t • autonomousInteraction m w hw hwp ha z (returnClock t) :=
  projectedMixed_smul_left m (periodicCoreField a z) (w (returnClock t))
    (periodicCoreField_contDiff ha z) (hw (returnClock t))
    (periodicCoreField_periodic a z) (hwp (returnClock t)) (returnPulse t)

/-- The actual chain rule in H^m. Only the autonomous equation along
[-1,0] is supplied; the return cancellation is a conclusion. -/
theorem homogeneousPath_hasDerivAt {a : ℝ} (ha : 0 < a) (z : Plane)
    (hhom : ∀ s ∈ Icc (-1 : ℝ) 0,
      HasDerivAt (homogeneousCurve m w hw hwp)
        (-autonomousInteraction m w hw hwp ha z s) s) (t : ℝ) :
    HasDerivAt (homogeneousPath m w hw hwp)
      (-homogeneousInteraction m w hw hwp ha z t) t := by
  have hs := (hhom (returnClock t) (returnClock_mem_Icc t)).scomp t
    (returnClock_hasDerivAt t)
  change HasDerivAt (fun s => homogeneousCurve m w hw hwp (returnClock s)) _ t
  simpa only [Function.comp_def, homogeneousInteraction_eq_smul,
    smul_neg] using hs

theorem homogeneousPath_equation {a : ℝ} (ha : 0 < a) (z : Plane)
    (hhom : ∀ s ∈ Icc (-1 : ℝ) 0,
      HasDerivAt (homogeneousCurve m w hw hwp)
        (-autonomousInteraction m w hw hwp ha z s) s) (t : ℝ) :
    deriv (homogeneousPath m w hw hwp) t +
      homogeneousInteraction m w hw hwp ha z t = 0 := by
  rw [(homogeneousPath_hasDerivAt m w hw hwp ha z hhom t).deriv, neg_add_cancel]

@[simp] theorem homogeneousPath_zero :
    homogeneousPath m w hw hwp 0 = homogeneousCurve m w hw hwp 0 := by
  simp only [homogeneousPath, returnClock_zero]

@[simp] theorem homogeneousPath_one :
    homogeneousPath m w hw hwp 1 = homogeneousCurve m w hw hwp 0 := by
  simp only [homogeneousPath, returnClock_one]

/-- The total physical field is independently defined as the sum of the
time-changed homogeneous field and the injected centered vortex. -/
def totalPhysical (R amp : ℝ) (z : Plane) (t : ℝ) (p : Plane) : Plane :=
  w (returnClock t) p + physicalPath R amp z t p

include hw in
theorem totalPhysical_contDiff {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (totalPhysical w R amp z t) :=
  (hw (returnClock t)).add (physicalPath_contDiff hR amp z t)

include hwp in
theorem totalPhysical_periodic (R amp : ℝ) (z p : Plane) (t : ℝ)
    (n : Periodization.Lattice) :
    totalPhysical w R amp z t (p + Periodization.shift 1 n) =
      totalPhysical w R amp z t p :=
  congrArg₂ (· + ·) (hwp (returnClock t) p n) (physicalPath_periodic R amp z p t n)

/-- The actual Sobolev total trajectory. -/
def totalPath {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane) (t : ℝ) :
    Sobolev (m : ℝ) :=
  homogeneousPath m w hw hwp t + path m hR amp z t

/-- Its physical representative is exactly the independently defined sum. -/
theorem totalPath_eq_planarSobolev {R : ℝ} (hR : 0 < R)
    (amp : ℝ) (z : Plane) (t : ℝ) :
    totalPath m w hw hwp hR amp z t =
      planarSobolev m (totalPhysical w R amp z t)
        (totalPhysical_contDiff w hw hR amp z t)
        (fun p n => totalPhysical_periodic w hwp R amp z p t n) := by
  rw [show totalPath m w hw hwp hR amp z t =
      planarSobolev m (w (returnClock t)) (hw (returnClock t)) (hwp (returnClock t)) +
        path m hR amp z t from rfl]
  rw [path_eq_planarSobolev]
  exact (planarSobolev_add m (w (returnClock t)) (physicalPath R amp z t)
    (hw (returnClock t)) (physicalPath_contDiff hR amp z t)
    (hwp (returnClock t)) (fun p n => physicalPath_periodic R amp z p t n)).symm

/-- The full physical mixed convection of the total field with the actual
background, followed by the actual Leray projector. -/
def totalInteraction {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (t : ℝ) : Sobolev (m : ℝ) :=
  projectedMixed m (physicalBackground a z t) (totalPhysical w R amp z t)
    (physicalBackground_contDiff ha z t) (totalPhysical_contDiff w hw hR amp z t)
    (fun p n => physicalBackground_periodic a z p t n)
    (fun p n => totalPhysical_periodic w hwp R amp z p t n)

theorem totalInteraction_eq_add {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (t : ℝ) :
    totalInteraction m w hw hwp ha hR amp z t =
      homogeneousInteraction m w hw hwp ha z t + interaction m ha hR amp z t :=
  projectedMixed_add_right m (physicalBackground a z t)
    (w (returnClock t)) (physicalPath R amp z t)
    (physicalBackground_contDiff ha z t) (hw (returnClock t))
    (physicalPath_contDiff hR amp z t)
    (fun p n => physicalBackground_periodic a z p t n)
    (hwp (returnClock t)) (fun p n => physicalPath_periodic R amp z p t n)

/-- The complete trajectory has an actual H^m derivative equal to forcing
minus full projected mixed convection. Homogeneous solution existence remains
the explicit `hhom` premise, with no bounded-generator assertion. -/
theorem totalPath_hasDerivAt {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (hhom : ∀ s ∈ Icc (-1 : ℝ) 0,
      HasDerivAt (homogeneousCurve m w hw hwp)
        (-autonomousInteraction m w hw hwp ha z s) s) (t : ℝ) :
    HasDerivAt (totalPath m w hw hwp hR amp z)
      (source m hR amp t - totalInteraction m w hw hwp ha hR amp z t) t := by
  have hh := homogeneousPath_hasDerivAt m w hw hwp ha z hhom t
  have hi : HasDerivAt (path m hR amp z)
      (source m hR amp t - interaction m ha hR amp z t) t := by
    rw [← eq_sub_of_add_eq (path_equation m ha hsmall hR amp z hz t)]
    exact (path_hasDerivAt m hR amp z t).differentiableAt.hasDerivAt
  have hs : HasDerivAt (totalPath m w hw hwp hR amp z)
      (-homogeneousInteraction m w hw hwp ha z t +
        (source m hR amp t - interaction m ha hR amp z t)) t := hh.add hi
  have heq : -homogeneousInteraction m w hw hwp ha z t +
        (source m hR amp t - interaction m ha hR amp z t) =
      source m hR amp t - totalInteraction m w hw hwp ha hR amp z t := by
    rw [totalInteraction_eq_add]
    abel
  rwa [heq] at hs

theorem totalPath_equation {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (hhom : ∀ s ∈ Icc (-1 : ℝ) 0,
      HasDerivAt (homogeneousCurve m w hw hwp)
        (-autonomousInteraction m w hw hwp ha z s) s) (t : ℝ) :
    deriv (totalPath m w hw hwp hR amp z) t +
      totalInteraction m w hw hwp ha hR amp z t = source m hR amp t := by
  rw [(totalPath_hasDerivAt m w hw hwp ha hsmall hR amp z hz hhom t).deriv,
    sub_add_cancel]

@[simp] theorem totalPath_zero {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane) :
    totalPath m w hw hwp hR amp z 0 = homogeneousCurve m w hw hwp 0 := by
  simp only [totalPath, homogeneousPath_zero, path_zero, add_zero]

@[simp] theorem totalPath_one {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane) :
    totalPath m w hw hwp hR amp z 1 =
      homogeneousCurve m w hw hwp 0 + amp • centeredSobolev m hR z := by
  simp only [totalPath, homogeneousPath_one, path_one]

/-- The complete conditional return statement: actual forced equation and
both endpoints. The original initial field returns unchanged while the
injected seed acquires exactly its prescribed translated increment. -/
theorem complete_return {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R)
    (amp : ℝ) (z : Plane) (hz : ‖z‖ + R < 2 * a)
    (hhom : ∀ s ∈ Icc (-1 : ℝ) 0,
      HasDerivAt (homogeneousCurve m w hw hwp)
        (-autonomousInteraction m w hw hwp ha z s) s) :
    (∀ t, deriv (totalPath m w hw hwp hR amp z) t +
      totalInteraction m w hw hwp ha hR amp z t = source m hR amp t) ∧
    totalPath m w hw hwp hR amp z 0 = homogeneousCurve m w hw hwp 0 ∧
    totalPath m w hw hwp hR amp z 1 =
      homogeneousCurve m w hw hwp 0 + amp • centeredSobolev m hR z :=
  ⟨totalPath_equation m w hw hwp ha hsmall hR amp z hz hhom,
    totalPath_zero m w hw hwp hR amp z, totalPath_one m w hw hwp hR amp z⟩

/-- Actual planar divergence is additive on the supplied smooth fields. -/
theorem physical_divergence_add {u v : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (p : Plane) :
    PhysicalStress.divergence (fun q => u q + v q) p =
      PhysicalStress.divergence u p + PhysicalStress.divergence v p := by
  simp only [PhysicalStress.divergence, PhysicalStress.directional, Prod.fst_add, Prod.snd_add]
  rw [fderiv_fun_add (hu.fst.differentiable (by simp) p)
      (hv.fst.differentiable (by simp) p),
    fderiv_fun_add (hu.snd.differentiable (by simp) p)
      (hv.snd.differentiable (by simp) p)]
  simp only [add_apply]
  ring

include hw in
/-- When the supplied autonomous field is physically solenoidal along the
required parameter interval, so is the complete physical return field. -/
theorem totalPhysical_divergence {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane)
    (hsol : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ p, PhysicalStress.divergence (w s) p = 0)
    (t : ℝ) (p : Plane) :
    PhysicalStress.divergence (totalPhysical w R amp z t) p = 0 := by
  change PhysicalStress.divergence
    (fun q => w (returnClock t) q + physicalPath R amp z t q) p = 0
  rw [physical_divergence_add (hw (returnClock t)) (physicalPath_contDiff hR amp z t),
    hsol (returnClock t) (returnClock_mem_Icc t), physicalPath_divergence hR, add_zero]

/-- This optional solenoidality conclusion uses actual physical divergence
of the autonomous family; it is not built into the definition of the path. -/
theorem projection_totalPath {R : ℝ} (hR : 0 < R) (amp : ℝ) (z : Plane)
    (hsol : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ p, PhysicalStress.divergence (w s) p = 0)
    (t : ℝ) :
    projection (m : ℝ) (totalPath m w hw hwp hR amp z t) =
      totalPath m w hw hwp hR amp z t := by
  rw [totalPath_eq_planarSobolev]
  exact projection_ofPeriodicPlanar_of_divergence_zero m _ _ _
    (totalPhysical_divergence w hw hR amp z hsol t)

end FlowAnalysis.LinearizedReturn
