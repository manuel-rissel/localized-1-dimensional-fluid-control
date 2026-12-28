module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReconstructionJet

/-! # Joint smoothness in physical time and position

Induction on the joint differentiability order uses the time derivative
of the coherent Sobolev family and its two spatial derivatives. The
argument holds on the closed slab, including its time endpoints.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth smooth)
open scoped ContDiff
set_option maxHeartbeats 550000

variable {S : ℝ} {u : ℝ → SmoothField}

def curveValue (u : ℝ → SmoothField) (p : ℝ × Plane) : ℝ :=
  scalarLift (readScalar (ofSmooth 2 (u p.1))) p.2

private theorem space_smooth (v : SmoothField) :
    ContDiff ℝ ∞ (scalarLift (readScalar (ofSmooth 2 v))) := by
  rw [readScalar_lift]
  exact (smooth v).fst.comp ((contDiff_const (c := period⁻¹)).smul contDiff_id)

private theorem space_coord (v : SmoothField) (x : Plane) (i : Fin 2) :
    fderiv ℝ (scalarLift (readScalar (ofSmooth 2 v))) x (direction i) =
      period⁻¹ * scalarLift (readScalar (ofSmooth 2 (unitWord [i] v))) x := by
  have h := congrFun (readWord_lift [i] v) x
  change period⁻¹ ^ [i].length *
    scalarLift (readScalar (unitDerivative 2 [i] (ofSmooth (2+[i].length) v))) x = _ at h
  rw [unitDerivative_smooth, List.length_cons, List.length_nil, zero_add, pow_one] at h
  exact h.symm

private def X₀ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ Plane)
private def X₁ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ Plane)

private theorem split (A : Plane →L[ℝ] ℝ) :
    A.comp (ContinuousLinearMap.snd ℝ ℝ Plane) = A (direction 0) • X₀ + A (direction 1) • X₁ := by
  apply ContinuousLinearMap.ext
  intro p
  change A p.2 = A (direction 0) * p.2.1 + A (direction 1) * p.2.2
  have hp : p.2.1 • direction 0 + p.2.2 • direction 1 = p.2 := by
    ext <;> simp [direction]
  simpa only [map_add, map_smul, smul_eq_mul, mul_comm] using (congrArg A hp).symm

private theorem joint_order (n : ℕ) (hS : 0 < S) (h : SmoothCurve S u) :
    ContDiffOn ℝ n (curveValue u) (Icc 0 S ×ˢ univ) := by
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    have hg := (readScalar.contDiff.comp_contDiffOn (h 2)).continuousOn
    exact (hg.comp continuousOn_fst (fun _ hp => hp.1)).eval
      ((PeriodGeometry.toTorus_continuous period).comp continuous_snd).continuousOn
  | succ n ih =>
    obtain ⟨v, hv, hd⟩ := h.time hS
    let D := fun p => curveValue v p • ContinuousLinearMap.fst ℝ ℝ Plane +
      ((period⁻¹ * curveValue (fun t => unitWord [0] (u t)) p) • X₀ +
       (period⁻¹ * curveValue (fun t => unitWord [1] (u t)) p) • X₁)
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      ((uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ)]
    refine ⟨by simp, D, ?_, ?_⟩
    · exact ((ih hv).smul contDiffOn_const).add
        (((contDiffOn_const.mul (ih (h.partial 0))).smul contDiffOn_const).add
          ((contDiffOn_const.mul (ih (h.partial 1))).smul contDiffOn_const))
    · intro p hp
      have ht := readScalar.hasFDerivAt.comp_hasDerivWithinAt p.1 (hd p.1 hp.1 2)
      have hx := ((space_smooth (u p.1)).differentiable (by simp) p.2).hasFDerivAt
      have hj := joint_evaluation (p := p) ht hx
      rw [split, space_coord, space_coord] at hj
      exact hj

theorem SmoothCurve.joint (h : SmoothCurve S u) :
    ContDiffOn ℝ ∞ (curveValue u) (Icc 0 S ×ˢ univ) := by
  by_cases hS : 0 < S
  · exact contDiffOn_infty.mpr fun n => joint_order n hS h
  · apply ((space_smooth (u 0)).comp contDiff_snd).contDiffOn.congr
    intro p hp
    have he : p.1 = 0 := le_antisymm (hp.1.2.trans (le_of_not_gt hS)) hp.1.1
    simp only [curveValue, he, Function.comp_apply]

theorem reconstruct_smooth (w : ℝ → Scalar)
    (hw : ∀ m, ∃ v : ℝ → Space m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, scalar m (v t) = w t) :
    ∃ f : ℝ → C(Torus, ℝ), (∀ t ∈ Icc 0 S, ⇑(f t) =ᵐ[haar] ⇑(w t)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Plane => scalarLift (f p.1) p.2) (Icc 0 S ×ˢ univ) := by
  obtain ⟨u, hu, he⟩ := smooth_curve w hw
  refine ⟨fun t => readScalar (ofSmooth 2 (u t)), fun t ht => ?_, hu.joint⟩
  rw [← scalar_encode 2 (he t ht 2)]
  exact readScalar_ae _

end Planar.Linearised.Periodic
