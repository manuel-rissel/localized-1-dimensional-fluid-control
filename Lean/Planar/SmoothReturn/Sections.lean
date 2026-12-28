module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Conservation
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import FlowAnalysis.SmoothParametricIntegral

/-! # Smooth functions with values in continuous functions on a compact set -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {E F V G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set V} {f : E × V → F}

/-- Regard the last variable as a parameter in a compact set. -/
def sectionMap (K : Set V) {f : E × V → F} (hf : Continuous f) (x : E) : C(K,F) :=
  ⟨fun v => f (x,v.1),hf.comp (continuous_const.prodMk continuous_subtype_val)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ V] in
theorem section_continuous (hf : Continuous f) : Continuous (sectionMap K hf) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

variable [CompactSpace K]

def onSection (a : C(K,E →L[ℝ] F)) : E →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => a t x,a.continuous.clm_apply continuous_const⟩
      map_add' := by intro x y; ext t; exact (a t).map_add x y
      map_smul' := by intro c x; ext t; exact (a t).map_smul c x } ‖a‖ fun x =>
        (ContinuousMap.norm_le _ (by positivity : 0 ≤ ‖a‖ * ‖x‖)).mpr fun t =>
          ((a t).le_opNorm x).trans (mul_le_mul_of_nonneg_right
            (a.norm_coe_le_norm t) (norm_nonneg x))

def asCLM (L : E →ₗ[ℝ] F) (h : ∀ x, ‖L x‖ ≤ 1 * ‖x‖) : E →L[ℝ] F :=
  L.mkContinuous 1 h

def exchange : C(K,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K,F) :=
  by
    let L : C(K,E →L[ℝ] F) →ₗ[ℝ] (E →L[ℝ] C(K,F)) :=
      { toFun := onSection
        map_add' := by intros; ext; rfl
        map_smul' := by intros; ext; rfl }
    have hb : ∀ a, ‖L a‖ ≤ 1 * ‖a‖ := by
      intro a
      rw [one_mul]
      exact (onSection a).opNorm_le_bound (norm_nonneg a) fun x =>
          (ContinuousMap.norm_le _ (by positivity : 0 ≤ ‖a‖ * ‖x‖)).mpr fun t =>
            ((a t).le_opNorm x).trans (mul_le_mul_of_nonneg_right
              (a.norm_coe_le_norm t) (norm_nonneg x))
    exact asCLM (E := C(K,E →L[ℝ] F)) (F := E →L[ℝ] C(K,F)) L hb

def firstD (f : E × V → F) (p : E × V) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E V)

theorem firstD_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (firstD f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem section_derivative (h : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (sectionMap K h.continuous)
      (exchange (sectionMap K (firstD_smooth h).continuous x)) x := by
  let D := sectionMap K (firstD_smooth h).continuous
  have hd (z : E) (v : K) : HasFDerivAt (fun y => f (y,v.1)) (D z v) z :=
    (h.differentiable (by simp) (z,v.1)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const v.1 z))
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous D := section_continuous _
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) ε hε
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun v => ?_
  exact (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => (hd z v).differentiableAt)
    (fun z hz => by
      rw [(hd z v).fderiv]
      exact ((D z-D x).norm_coe_le_norm v).trans
        (by rw [← dist_eq_norm]; exact (hδ' hz).le))
    (Metric.mem_ball_self hδ) hy

theorem section_smooth (K : Set V) [CompactSpace K] (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sectionMap K h.continuous) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (section_continuous _)
  | succ n ih =>
    rw [Nat.cast_succ]
    apply contDiff_succ_iff_hasFDerivAt.mpr
    exact ⟨_,exchange.contDiff.comp (ih (firstD_smooth h)),section_derivative h⟩

theorem section_iterated (h : ContDiff ℝ ∞ f) (x : E) (n : ℕ) (v : Fin n → E) (t : K) :
    iteratedFDeriv ℝ n (sectionMap K h.continuous) x v t =
      iteratedFDeriv ℝ n (fun y => f (y,t.1)) x v := by
  let L : C(K,F) →L[ℝ] F := ContinuousMap.evalCLM ℝ t
  exact (congrArg (fun Q => Q v) (L.iteratedFDeriv_comp_left
    ((section_smooth K h).contDiffAt (x := x)) (i := n) (by simp))).symm

theorem section_bound (h : ContDiff ℝ ∞ f) {x : E} {n : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (he : ∀ t ∈ K, ‖iteratedFDeriv ℝ n (fun y => f (y,t)) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (sectionMap K h.continuous) x‖ ≤ B := by
  apply ContinuousMultilinearMap.opNorm_le_bound hb
  intro v
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [section_iterated h]
  exact ((iteratedFDeriv ℝ n (fun y => f (y,t.1)) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (he _ t.property) (by positivity))

end Planar.Interior.SmoothReturn
