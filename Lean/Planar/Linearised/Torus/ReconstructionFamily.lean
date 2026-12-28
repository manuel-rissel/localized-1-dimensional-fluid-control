module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Reconstruction
public import FlowAnalysis.DerivativeEnergyCancellation

/-! # Joint continuity of the actual spatial derivatives

A coordinate word of length k has a bounded realization from H^(k+2)
to continuous functions on the physical torus. Continuous lifts at all
orders therefore give joint continuity of all spatial derivatives, with
no differentiability assumption on the parameter space.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth smooth periodic ofSmooth_dense)
open DerivativeEnergyCancellation (planarWord planarWord_contDiff planarWord_periodic
  ofPeriodicPlanar_planarWord)
open SobolevSmoothReconstruction (derivativeMap derivativeMap_ofSmoothVector)
open scoped ContDiff Topology
set_option maxHeartbeats 500000

/-- The first index is differentiated first. -/
def spatialWord (js : List (Fin 2)) (f : Plane → ℝ) : Plane → ℝ :=
  Concentration.directionalWord (js.map direction) f

def unitWord (js : List (Fin 2)) (v : SmoothField) : SmoothField :=
  ⟨planarWord v js, planarWord_contDiff v (smooth v) js, planarWord_periodic v (periodic v) js⟩

private theorem unitWord_ambient (m : ℕ) (js : List (Fin 2)) (v : SmoothField) :
    derivativeMap m js (ofSmooth (m + js.length) v).val = (ofSmooth m (unitWord js v)).val := by
  have he := derivativeMap_ofSmoothVector m js
    (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v))
  rw [ofPeriodicPlanar_planarWord] at he
  exact he

def unitDerivative (m : ℕ) (js : List (Fin 2)) : Space (m + js.length) →L[ℝ] Space m :=
  (((derivativeMap m js).restrictScalars ℝ).comp
    (RealSmoothSobolev.ambient (m + js.length))).codRestrict _ (fun v => by
      change derivativeMap m js v.val ∈ RealSmoothSobolev.space m
      refine (ofSmooth_dense (m + js.length)).induction_on v ?_ ?_
      · exact (RealSmoothSobolev.smoothImage m).isClosed_topologicalClosure.preimage
          ((derivativeMap m js).continuous.comp (RealSmoothSobolev.ambient _).continuous)
      · intro u
        rw [unitWord_ambient]
        exact (ofSmooth m (unitWord js u)).property)

theorem unitDerivative_smooth (m : ℕ) (js : List (Fin 2)) (v : SmoothField) :
    unitDerivative m js (ofSmooth (m + js.length) v) = ofSmooth m (unitWord js v) :=
  Subtype.ext (unitWord_ambient m js v)

/-- The factor converts from unit to physical spatial derivatives. -/
def readWord (js : List (Fin 2)) : Space (2 + js.length) →L[ℝ] C(Torus, ℝ) :=
  (period⁻¹ ^ js.length) • (readScalar.comp (unitDerivative 2 js))

theorem readWord_lift (js : List (Fin 2)) (v : SmoothField) :
    scalarLift (readWord js (ofSmooth (2 + js.length) v)) =
      spatialWord js (scalarLift (readScalar (ofSmooth 2 v))) := by
  funext x
  change period⁻¹ ^ js.length *
    scalarLift (readScalar (unitDerivative 2 js (ofSmooth (2 + js.length) v))) x = _
  rw [unitDerivative_smooth, readScalar_lift, readScalar_lift]
  have he := PeriodDifferential.directionalWord_scale (smooth v).fst period⁻¹ 1
    (js.map direction) x
  simp only [one_mul, List.length_map] at he
  exact he.symm

variable {X : Type*} [TopologicalSpace X]

/-- If a scalar family has continuous lifts at every order, it has a
single, coherently lifted smooth realization. Only the first component
of each input lift is prescribed. -/
theorem smooth_family (w : X → Scalar)
    (hw : ∀ m, ∃ V : C(X, Space m), ∀ x, scalar m (V x) = w x) :
    ∃ u : X → SmoothField, (∀ x m, physical m (ofSmooth m (u x)) = encode (w x)) ∧
      ∀ m, Continuous (fun x => ofSmooth m (u x)) := by
  have hm (x : X) (m : ℕ) : MemHs m (encode (w x)) := by
    obtain ⟨V, hV⟩ := hw m
    rw [← hV x]
    exact scalar_mem m (V x)
  choose u hu using fun x => smooth_field (w x) (hm x)
  refine ⟨u, hu, fun m => ?_⟩
  obtain ⟨V, hV⟩ := hw m
  have hd (x y : X) : dist (ofSmooth m (u x)) (ofSmooth m (u y)) ≤ dist (V x) (V y) := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (mul_le_mul_iff_right₀ period_pos).mp
    have h := scalar_norm_le m (V x - V y)
    rw [(scalar m).map_sub, hV x, hV y, encode.map_sub] at h
    rw [← physical_norm m (ofSmooth m (u x) - ofSmooth m (u y)), (physical m).map_sub,
      hu x m, hu y m]
    exact h
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun y => hd y x) ?_)
  exact tendsto_iff_dist_tendsto_zero.mp (V.continuous.tendsto x)

theorem reconstruct_family (w : X → Scalar)
    (hw : ∀ m, ∃ V : C(X, Space m), ∀ x, scalar m (V x) = w x) :
    ∃ f : C(X, C(Torus, ℝ)), (∀ x, ⇑(f x) =ᵐ[haar] ⇑(w x)) ∧
      (∀ x, ContDiff ℝ ∞ (scalarLift (f x))) ∧
      ∀ js : List (Fin 2), Continuous (fun p : X × Plane =>
        spatialWord js (scalarLift (f p.1)) p.2) := by
  obtain ⟨u, hu, hc⟩ := smooth_family w hw
  let f : C(X, C(Torus, ℝ)) :=
    ⟨fun x => readScalar (ofSmooth 2 (u x)), readScalar.continuous.comp (hc 2)⟩
  refine ⟨f, fun x => ?_, fun x => ?_, fun js => ?_⟩
  · rw [← scalar_encode 2 (hu x 2)]
    exact readScalar_ae _
  · change ContDiff ℝ ∞ (scalarLift (readScalar (ofSmooth 2 (u x))))
    rw [readScalar_lift]
    exact (smooth (u x)).fst.comp ((contDiff_const (c := period⁻¹)).smul contDiff_id)
  · have h := ((readWord js).continuous.comp (hc (2 + js.length))).comp continuous_fst
      |>.eval ((PeriodGeometry.toTorus_continuous period).comp continuous_snd)
    refine h.congr fun p => ?_
    exact congrFun (readWord_lift js (u p.1)) p.2

end Planar.Linearised.Periodic
