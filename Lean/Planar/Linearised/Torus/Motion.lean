module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Moving
public import Planar.Linearised.Torus.Path
public import FlowAnalysis.PeriodicCoreField

/-! # Planar motion in the auxiliary time

The global suspension gives smooth dependence on both times and position.
Liouville's calculation only needs zero divergence between the two times.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open MeasureTheory Set FlowAnalysis ControlFoundations.Registry
open Planar.Interior.Passage Planar.Interior.SmoothFlow
open scoped ContDiff ENNReal
set_option maxHeartbeats 1400000

open FlowAnalysis.Periodization (shift)

/-- Motion in auxiliary time, before restriction to the physical interval. -/
structure Auxiliary where
  B : ℝ → ℝ → Plane → Plane
  smooth : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => B p.1.1 p.1.2 p.2)
  equivariant : ∀ r b x n, B r b (x + shift period n) = B r b x + shift period n
  identity : ∀ t x, B t t x = x
  compose : ∀ t r s x, B t r (B r s x) = B t s x
  jacobian : ∀ t s x, (fderiv ℝ (B t s) x).det = 1
  area : ∀ t s, MeasurePreserving (B t s) volume volume

variable {Z : VectorField (ℝ × Plane)} {U : ℝ → Plane → Plane}

theorem motion_smooth (Z : VectorField (ℝ × Plane)) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => motionMap Z p.1.1 p.1.2 p.2) :=
  ((flow_contDiff Z).comp ((contDiff_fst.fst.sub contDiff_fst.snd).prodMk
    (contDiff_fst.snd.prodMk contDiff_snd))).snd

theorem motion_deriv (hz : ∀ p, (Z.value p).1 = 1)
    (he : ∀ r x, (Z.value (r,x)).2 = U r x) (s t : ℝ) (x : Plane) :
    HasDerivAt (fun r => motionMap Z r s x) (U t (motionMap Z t s x)) t := by
  have h : HasDerivAt (fun r => motionMap Z r t (motionMap Z t s x))
      (Z.value (t,motionMap Z t s x)).2 t := motion_tangent
  simpa only [motion_comp hz,he] using h

theorem motion_det (hu : ContDiff ℝ ∞ (Function.uncurry U))
    (hd : ∀ r x, divergence (U r) x = 0)
    (hz : ∀ p, (Z.value p).1 = 1) (he : ∀ r x, (Z.value (r,x)).2 = U r x)
    (s t : ℝ) (x : Plane) :
    (fderiv ℝ (motionMap Z t s) x).det = 1 := by
  let a := min s t
  let L := max s t - a
  let F := fun r => motionMap Z (r+a) s
  let V := fun r => U (r+a)
  have hf : ContDiff ℝ ∞ (Function.uncurry F) :=
    (motion_smooth Z).comp (((contDiff_fst.add contDiff_const).prodMk contDiff_const).prodMk
      contDiff_snd)
  have hs : s-a ∈ Icc 0 L :=
    ⟨sub_nonneg.mpr (min_le_left _ _),sub_le_sub (le_max_left s t) le_rfl⟩
  have ht : t-a ∈ Icc 0 L :=
    ⟨sub_nonneg.mpr (min_le_right _ _),sub_le_sub (le_max_right s t) le_rfl⟩
  have hi : F (s-a) = id := by
    unfold F
    rw [sub_add_cancel]
    exact funext (motion_identity Z s)
  have det := Wall.determinant_one isOpen_univ hf
    (V := V) (fun r _ => hu.comp ((contDiff_const (c := r+a)).prodMk contDiff_id))
    (fun r _ y _ => (motion_deriv hz he s (r+a) y).comp_add_const r a)
    (fun _ _ _ _ => mem_univ _) (fun r _ y _ => hd (r+a) y) hs ht hi (mem_univ x)
  simpa only [F,sub_add_cancel] using det

theorem motion_area (hz : ∀ p, (Z.value p).1 = 1) (s t : ℝ)
    (hd : ∀ x, (fderiv ℝ (motionMap Z t s) x).det = 1) :
    MeasurePreserving (motionMap Z t s) volume volume := by
  let f := motionMap Z t s
  have hf : ContDiff ℝ ∞ f := (motion_smooth Z).comp ((contDiff_const (c := (t,s))).prodMk contDiff_id)
  have hbij : Function.Bijective f :=
    Function.bijective_iff_has_inverse.mpr ⟨motionMap Z s t,
      fun x => by simp only [f,motion_comp hz,motion_identity],
      fun x => by simp only [f,motion_comp hz,motion_identity]⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure Plane)
    (s := univ) (f := f) (f' := fderiv ℝ f) MeasurableSet.univ.nullMeasurableSet
    (fun x _ => (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) hbij.1.injOn
  rw [image_univ,hbij.2.range_eq,Measure.restrict_univ] at h
  exact ⟨hf.continuous.measurable,by
    have hw : (volume : Measure Plane).withDensity (fun _ => (1 : ℝ≥0∞)) = volume := withDensity_one
    simpa only [f,hd,abs_one,ENNReal.ofReal_one,hw] using h⟩

end Planar.Linearised.Periodic
