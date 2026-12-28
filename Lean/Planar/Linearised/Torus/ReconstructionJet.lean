module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReconstructionFamily
public import FlowAnalysis.SmoothSobolevLimit

/-! # Time and space derivatives of a coherent smooth path

A compatible family of Sobolev derivatives determines a single smooth
field at each time. Differentiating evaluation in both variables requires
only the time derivative in the uniform norm and the spatial derivative
at the given time.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth smooth)
open scoped ContDiff Topology
set_option maxHeartbeats 300000

private theorem first_projection (m : ℕ) :
    ∃ P : Space m →L[ℝ] Space m, ∀ v, physical m (P v) = encode (scalar m v) := by
  choose p hp using fun v =>
    (physical_range_iff m (encode (scalar m v))).mpr ⟨encode_real _, scalar_mem m v⟩
  let L : Space m →ₗ[ℝ] Space m := {
    toFun := p
    map_add' := fun x y => by
      apply physical_injective m
      rw [hp, (physical m).map_add, hp, hp, (scalar m).map_add, encode.map_add]
    map_smul' := fun c x => by
      apply physical_injective m
      rw [hp, RingHom.id_apply, (physical m).map_smul, hp, (scalar m).map_smul, encode.map_smul] }
  refine ⟨L.mkContinuous 1 ?_, hp⟩
  intro v
  rw [one_mul]
  apply (mul_le_mul_iff_right₀ period_pos).mp
  change period * ‖p v‖ ≤ _
  rw [← physical_norm m (p v), hp]
  exact scalar_norm_le m v

def SmoothCurve (S : ℝ) (u : ℝ → SmoothField) : Prop :=
  ∀ m, ContDiffOn ℝ ∞ (fun t => ofSmooth m (u t)) (Icc 0 S)

variable {S : ℝ} {u : ℝ → SmoothField}

theorem smooth_curve (w : ℝ → Scalar)
    (hw : ∀ m, ∃ v : ℝ → Space m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, scalar m (v t) = w t) :
    ∃ u : ℝ → SmoothField, SmoothCurve S u ∧
      ∀ t ∈ Icc 0 S, ∀ m, physical m (ofSmooth m (u t)) = encode (w t) := by
  have hm (t : ℝ) (ht : t ∈ Icc 0 S) (m : ℕ) : MemHs m (encode (w t)) := by
    obtain ⟨v, _, hv⟩ := hw m
    rw [← hv t ht]
    exact scalar_mem m _
  choose! u hu using fun t ht => smooth_field (w t) (hm t ht)
  refine ⟨u, fun m => ?_, hu⟩
  obtain ⟨v, hd, hv⟩ := hw m
  obtain ⟨P, hP⟩ := first_projection m
  apply (P.contDiff.comp_contDiffOn hd).congr
  intro t ht
  apply physical_injective m
  rw [Function.comp_apply, hu t ht, hP, hv t ht]

theorem SmoothCurve.partial (h : SmoothCurve S u) (i : Fin 2) :
    SmoothCurve S (fun t => unitWord [i] (u t)) := by
  intro m
  apply ((unitDerivative m [i]).contDiff.comp_contDiffOn (h (m+1))).congr
  intro t _
  exact (unitDerivative_smooth m [i] _).symm

/-- Differentiability in time of one coherent family produces another. -/
theorem SmoothCurve.time (h : SmoothCurve S u) (hS : 0 < S) :
    ∃ v : ℝ → SmoothField, SmoothCurve S v ∧
      ∀ t ∈ Icc 0 S, ∀ m, HasDerivWithinAt (fun r => ofSmooth m (u r))
        (ofSmooth m (v t)) (Icc 0 S) t := by
  let D (m : ℕ) := derivWithin (fun t => ofSmooth m (u t)) (Icc 0 S)
  have hd (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasDerivWithinAt (fun r => ofSmooth m (u r)) (D m t) (Icc 0 S) t :=
    ((h m).differentiableOn (by simp) t ht).hasDerivWithinAt
  have he (t : ℝ) (ht : t ∈ Icc 0 S) (m : ℕ) : (D m t).val.val = (D 0 t).val.val := by
    have ha (n : ℕ) : HasDerivWithinAt
        (fun r => TorusSmooth.vectorL2 (SobolevLens.ofPeriodicPlanar (u r)
          (smooth (u r)) (RealSmoothSobolev.periodic (u r)))) (D n t).val.val (Icc 0 S) t := by
      have hh := (RealSobolevScale.toL2 n).hasFDerivAt.comp_hasDerivWithinAt t (hd n t ht)
      simpa only [Function.comp_def, RealSobolevScale.toL2_ofSmooth] using! hh
    exact (uniqueDiffOn_Icc hS t ht).eq_deriv _ (ha m) (ha 0)
  let v (t : ℝ) := if ht : t ∈ Icc 0 S then
    SmoothSobolevLimit.coherentField (fun m => D m t) (he t ht) else 0
  have hv (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) : ofSmooth m (v t) = D m t := by
    simp only [v, dite_eq_left ht]
    exact Subtype.ext (SmoothSobolevLimit.realize_coherentField _ _ m)
  refine ⟨v, fun m => ?_, fun t ht m => ?_⟩
  · exact ((h m).derivWithin (uniqueDiffOn_Icc hS) (by simp)).congr (hv m)
  · rw [hv m t ht]
    exact hd m t ht

theorem joint_evaluation {D : Set ℝ} {p : ℝ × Plane} {g : ℝ → C(Torus, ℝ)}
    {d : C(Torus, ℝ)} {A : Plane →L[ℝ] ℝ}
    (ht : HasDerivWithinAt g d D p.1) (hx : HasFDerivAt (scalarLift (g p.1)) A p.2) :
    HasFDerivWithinAt (fun y : ℝ × Plane => scalarLift (g y.1) y.2)
      (scalarLift d p.2 • ContinuousLinearMap.fst ℝ ℝ Plane +
        A.comp (ContinuousLinearMap.snd ℝ ℝ Plane)) (D ×ˢ univ) p := by
  have htime := ht.hasFDerivWithinAt.comp p hasFDerivWithinAt_fst
    (show MapsTo Prod.fst (D ×ˢ (univ : Set Plane)) D from fun _ hy => hy.1)
  have hspace := (hx.comp p hasFDerivAt_snd).hasFDerivWithinAt (s := D ×ˢ univ)
  have hc : Continuous (fun y : ℝ × Plane => scalarLift d y.2) :=
    d.continuous.comp ((PeriodGeometry.toTorus_continuous period).comp continuous_snd)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  have hsmall := hc.continuousWithinAt (s := D ×ˢ univ) (x := p) |>.tendsto
  filter_upwards [htime.isLittleO.bound he, hspace.isLittleO.bound he,
    hsmall.eventually (Metric.ball_mem_nhds _ he)] with y ht' hx' hd'
  have hb := ((g y.1 - g p.1 - (y.1-p.1) • d).norm_coe_le_norm (toTorus y.2)).trans ht'
  change ‖scalarLift (g y.1) y.2 - scalarLift (g p.1) y.2 -
    (y.1-p.1) * scalarLift d y.2‖ ≤ ε / 3 * ‖y-p‖ at hb
  change ‖scalarLift (g p.1) y.2 - scalarLift (g p.1) p.2 - A (y.2-p.2)‖ ≤
    ε / 3 * ‖y-p‖ at hx'
  have hd : ‖(scalarLift d y.2 - scalarLift d p.2) * (y.1-p.1)‖ ≤ ε / 3 * ‖y-p‖ := by
    rw [norm_mul]
    exact mul_le_mul (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hd').le)
      (norm_fst_le (y-p)) (norm_nonneg _) he.le
  change ‖scalarLift (g y.1) y.2 - scalarLift (g p.1) p.2 -
    (scalarLift d p.2 * (y.1-p.1) + A (y.2-p.2))‖ ≤ ε * ‖y-p‖
  simp only [Real.norm_eq_abs, abs_le] at hb hx' hd ⊢
  constructor <;> linarith

end Planar.Linearised.Periodic
