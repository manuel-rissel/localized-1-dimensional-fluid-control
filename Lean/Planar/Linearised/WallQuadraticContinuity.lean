module

public import Planar.Linearised.WallQuadraticProjection

/-! # Continuity of the wall projection in the C∞ topology

For arbitrary parameter spaces, continuity in the uniform norms of
all spatial derivatives on the closed fluid region is equivalent to
continuity of all completed Sobolev jets. Only spatial smoothness of
the individual slices is assumed.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Quadratic

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open Planar.WallData (region restrictTo sample)
open scoped ContDiff

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
variable {X : Type*} [TopologicalSpace X]
set_option maxHeartbeats 600000

private theorem continuous_tensor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (F : X → Plane [×j]→L[ℝ] E)
    (h : ∀ d, Continuous (fun x => F x d)) : Continuous F := by
  induction j with
  | zero =>
    let L := continuousMultilinearCurryFin0 ℝ Plane E
    have hc : Continuous (fun x => L (F x)) := h 0
    exact (L.symm.continuous.comp hc).congr fun x => L.symm_apply_apply (F x)
  | succ j ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Plane) E
    have hc : Continuous (fun x => L (F x)) := by
      apply continuous_clm_apply.mpr
      intro d
      exact ih _ (fun v => h (Fin.cons d v))
    exact (L.symm.continuous.comp hc).congr fun x => L.symm_apply_apply (F x)

private theorem continuous_scalar_apply (j : ℕ) (u : X → Smooth)
    (hu : ∀ m, Continuous (fun t => ofSmooth dom m (u t))) (d : Fin j → Plane) :
    Continuous (fun p : X × region dom => iteratedFDeriv ℝ j (u p.1).val p.2 d) := by
  induction j generalizing u with
  | zero =>
    have h := ((values dom).continuous.comp (hu 2)).comp (continuous_fst (Y := region dom))
    apply (h.eval continuous_snd).congr
    intro p
    simp only [Function.comp_apply,values_smooth,iteratedFDeriv_zero_apply]
    rfl
  | succ j ih =>
    let a := d (Fin.last j)
    let v := fun t => differentiate a (u t)
    have hv (m : ℕ) : Continuous (fun t => ofSmooth dom m (v t)) :=
      ((partialD dom m a).continuous.comp (hu (m+1))).congr (fun t => partialD_smooth dom m a (u t))
    apply (ih v hv (Fin.init d)).congr
    intro p
    rw [iteratedFDeriv_succ_apply_right]
    exact iteratedFDeriv_clm_apply_const_apply
      ((smooth (u p.1)).fderiv_right (m := ∞) (by simp)) (by simp : (j : ℕ∞ω) ≤ ∞)

private theorem scalar_criterion (u : X → Smooth) :
    (∀ m, Continuous (fun t => ofSmooth dom m (u t))) ↔
      ∀ j, Continuous (fun p : X × region dom => iteratedFDeriv ℝ j (u p.1).val p.2) := by
  constructor
  · intro hu j
    exact continuous_tensor j _ (continuous_scalar_apply dom j u hu)
  · intro hu m
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    let F : C(X × region dom, Plane [×(j:ℕ)]→L[ℝ] ℝ) := ⟨_,hu j⟩
    exact (sample dom 2).continuous.comp F.curry.continuous

def restrictedDerivative {u : Plane → Plane} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    C(region dom, Plane [×j]→L[ℝ] Plane) :=
  restrictTo dom (hu.continuous_iteratedFDeriv (by simp : (j:ℕ∞ω) ≤ ∞))

/-- A criterion for continuity in the uniform norm of every spatial
derivative, including the order-zero term. -/
theorem continuous_iff {u : X → Plane → Plane} (hu : ∀ t, ContDiff ℝ ∞ (u t)) :
    (∀ j, Continuous (fun t => restrictedDerivative dom (hu t) j)) ↔
      ∀ m, Continuous (fun t => jets dom m (hu t)) := by
  let a : X → Smooth := fun t => ⟨fun x => (u t x).1,(hu t).fst⟩
  let b : X → Smooth := fun t => ⟨fun x => (u t x).2,(hu t).snd⟩
  have he (j : ℕ) (p : X × region dom) (d : Fin j → Plane) :
      restrictedDerivative dom (hu p.1) j p.2 d =
        (iteratedFDeriv ℝ j (a p.1).val p.2 d, iteratedFDeriv ℝ j (b p.1).val p.2 d) := by
    have hh := iteratedFDeriv_prodMk (x := (p.2 : Plane))
      (smooth (a p.1)).contDiffAt (smooth (b p.1)).contDiffAt (by simp : (j:ℕ∞ω) ≤ ∞)
    exact congrArg (fun T => T d) hh
  constructor
  · intro h m
    have hh (j : ℕ) (d : Fin j → Plane) :
        Continuous (fun p : X × region dom => restrictedDerivative dom (hu p.1) j p.2 d) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Plane) Plane d).continuous.comp
        (((h j).comp continuous_fst).eval continuous_snd)
    have ha := (scalar_criterion dom a).mpr (fun j => continuous_tensor j _ fun d =>
      (hh j d).fst.congr fun p => congrArg Prod.fst (he j p d))
    have hb := (scalar_criterion dom b).mpr (fun j => continuous_tensor j _ fun d =>
      (hh j d).snd.congr fun p => congrArg Prod.snd (he j p d))
    exact (ha m).prodMk (hb m)
  · intro h j
    have ha := (scalar_criterion dom a).mp (fun m => (h m).fst) j
    have hb := (scalar_criterion dom b).mp (fun m => (h m).snd) j
    have hc : Continuous (fun p : X × region dom => restrictedDerivative dom (hu p.1) j p.2) := by
      apply continuous_tensor j
      intro d
      let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Plane) ℝ d
      exact ((L.continuous.comp ha).prodMk (L.continuous.comp hb)).congr fun p => (he j p d).symm
    exact (⟨_,hc⟩ : C(X × region dom, Plane [×j]→L[ℝ] Plane)).curry.continuous

/-- The projection takes every continuous C∞ family to a continuous
C∞ family. Its values in L² are the orthogonal projections. -/
theorem continuous_leray {u : X → Plane → Plane} (hu : ∀ t, ContDiff ℝ ∞ (u t))
    (hc : ∀ j, Continuous (fun t => restrictedDerivative dom (hu t) j)) :
    ∃ (v : X → Plane → Plane) (hv : ∀ t, ContDiff ℝ ∞ (v t)),
      (∀ t, realize dom 0 (jets dom 0 (hv t)) = project Ω (realize dom 0 (jets dom 0 (hu t)))) ∧
      (∀ t m, jets dom m (hv t) = leray dom m (jets dom m (hu t))) ∧
      ∀ j, Continuous (fun t => restrictedDerivative dom (hv t) j) := by
  choose v hv he _ _ using fun t => smooth_leray dom (hu t)
  refine ⟨v,hv,fun t => ?_,fun t m => (he t m).symm,?_⟩
  · rw [← he,realize_leray]
  · apply (continuous_iff dom hv).mpr
    exact fun m => ((leray dom m).continuous.comp ((continuous_iff dom hu).mp hc m)).congr
      (fun t => he t m)

end Planar.Linearised.Wall.Quadratic
