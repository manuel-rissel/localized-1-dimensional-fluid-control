module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Jacobian
public import Planar.WallFlow.Invariance

/-! # Area-preserving transport for a smooth time-dependent tangent velocity -/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open MeasureTheory Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.WallFlow Planar.Interior.Passage Planar.Interior.SmoothFlow
open scoped ContDiff Topology Interval ENNReal
variable {Ω Γ : Set Plane} {V : ℝ → Plane → Plane} {s t S : ℝ}
local notation "I" => Time S
set_option maxHeartbeats 1800000

private theorem moving_smooth (Z : VectorField (ℝ × Plane)) (s : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => motionMap Z t s)) :=
  ((flow_contDiff Z).comp ((contDiff_fst.sub contDiff_const).prodMk
    (contDiff_const.prodMk contDiff_snd))).snd

private theorem moving_derivative (Z : VectorField (ℝ × Plane)) (hz : ∀ p, (Z.value p).1 = 1)
    (s t : ℝ) (x : Plane) :
    HasDerivAt (fun r => motionMap Z r s x) (Z.value (t,motionMap Z t s x)).2 t := by
  have h : HasDerivAt (fun r => motionMap Z r t (motionMap Z t s x))
      (Z.value (t,motionMap Z t s x)).2 t := motion_tangent
  simpa only [motion_comp hz] using h

private theorem moving_area (dom : Domain Ω Γ) (Z : VectorField (ℝ × Plane))
    (hz : ∀ p, (Z.value p).1 = 1) (s t : ℝ)
    (hi : MapsTo (motionMap Z t s) Ω Ω) (hj : MapsTo (motionMap Z s t) Ω Ω)
    (hd : ∀ x ∈ Ω, (fderiv ℝ (motionMap Z t s) x).det = 1) :
    MeasurePreserving (motionMap Z t s) (volume.restrict Ω) (volume.restrict Ω) := by
  let f := motionMap Z t s
  have hf : ContDiff ℝ ∞ f := (moving_smooth Z s).comp (contDiff_const.prodMk contDiff_id)
  have hinj : Function.Injective f := Function.LeftInverse.injective (g := motionMap Z s t)
    (fun x => by simp only [f,motion_comp hz,motion_identity])
  have he : f '' Ω = Ω := by
    refine Subset.antisymm hi.image_subset (fun x hx => ?_)
    exact ⟨_,hj hx,by simp only [f,motion_comp hz,motion_identity]⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure Plane)
    (s := Ω) (f := f) (f' := fderiv ℝ f) dom.isOpen.measurableSet.nullMeasurableSet
    (fun x _ => (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) hinj.injOn
  have hw : (fun x => ENNReal.ofReal |(fderiv ℝ f x).det|) =ᵐ[volume.restrict Ω]
      (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
    simp only [f,hd x hx,abs_one,ENNReal.ofReal_one]
  have h1 : (volume.restrict Ω).withDensity (fun _ => (1:ℝ≥0∞)) = volume.restrict Ω := withDensity_one
  rw [he,withDensity_congr_ae hw,h1] at h
  exact ⟨hf.continuous.measurable,h⟩

/-- Construction from the path alone. The identity, composition, area,
trajectory equation and invariance of the interior hold for all pairs
of times on the closed interval. -/
theorem moving_flow (dom : Domain Ω Γ) (hS : 0 ≤ S)
    (hv : ContDiff ℝ ∞ (Function.uncurry V)) (ht : Tangent dom S V)
    (hd : ∀ r ∈ Icc 0 S, ∀ x ∈ Ω, FlowAnalysis.PhysicalStress.divergence (V r) x = 0) :
    ∃ F : Flow S (volume.restrict Ω), (∀ s t, MapsTo (F.Φ t s) Ω Ω) ∧
      ∃ Φ : ℝ → ℝ → Plane → Plane,
        ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => Φ p.1.1 p.1.2 p.2) ∧
        (∀ t s : I, ⇑(F.Φ t s) = Φ t s) ∧
        (∀ t s : I, ∀ x ∈ Ω, HasDerivAt (fun r => Φ r s x) (V t (Φ t s x)) t) ∧
        ∀ t s : I, ∀ x ∈ Ω, (fderiv ℝ (Φ t s) x).det = 1 := by
  obtain ⟨Z,hz,he,_⟩ := suspend dom S hv
  have hi := fun {r b : ℝ} (hr : r ∈ Icc 0 S) (hb : b ∈ Icc 0 S) =>
    stays_inside dom hv ht hz he hr hb
  have hp : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => motionMap Z p.1.1 p.1.2 p.2) :=
    ((flow_contDiff Z).comp ((contDiff_fst.fst.sub contDiff_fst.snd).prodMk
      (contDiff_fst.snd.prodMk contDiff_snd))).snd
  have hg (s : I) (r : ℝ) (hr : r ∈ Icc 0 S) (x : Plane) (hx : x ∈ Ω) :
      HasDerivAt (fun b => motionMap Z b s x) (V r (motionMap Z r s x)) r := by
    rw [← he r hr _ (subset_closure (hi hr s.property hx))]
    exact moving_derivative Z hz _ _ _
  have hdet (t s : I) (x : Plane) (hx : x ∈ Ω) :
      (fderiv ℝ (motionMap Z t s) x).det = 1 :=
    determinant_one dom.isOpen (moving_smooth Z s)
      (fun _ _ => hv.comp (contDiff_const.prodMk contDiff_id)) (hg s)
      (fun _ hr => hi hr s.property) hd s.property t.property (funext (motion_identity Z s)) hx
  let P : C(I × I,C(Plane,Plane)) := ContinuousMap.curry
    (⟨fun p => motionMap Z p.1.1 p.1.2 p.2,
      hp.continuous.comp (((continuous_subtype_val.comp continuous_fst.fst).prodMk
        (continuous_subtype_val.comp continuous_fst.snd)).prodMk continuous_snd)⟩ :
          C((I × I) × Plane,Plane))
  let F : Flow S (volume.restrict Ω) := {
    time := hS
    Φ t s := P (t,s)
    joint := P.continuous
    area t s := moving_area dom Z hz s t (hi t.property s.property)
      (hi s.property t.property) (hdet t s)
    identity t := motion_identity Z t
    compose t r s := motion_comp hz t r s }
  exact ⟨F,fun s t => hi t.property s.property,motionMap Z,hp,fun _ _ => rfl,
    fun t s => hg s t t.property,hdet⟩

end Planar.Linearised.Wall
