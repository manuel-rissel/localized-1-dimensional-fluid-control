module

public import Planar.Linearised.WallDerivativeSpace

/-! # Smooth curves of restricted fields

The order-zero component commutes with the integral of a continuous
curve in the completed jet norm. Its injectivity promotes the fundamental
theorem of calculus from L² to Hᵐ, without a time derivative estimate.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (read read_ae read_derivative)
open scoped ContDiff
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 650000

private theorem derivative_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {d : ℝ → E} (hc : Continuous d) (t : ℝ) :
    HasDerivAt (fun y => ∫ r in (0:ℝ)..y, d r) (d t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem smooth_tangent (m : ℕ) (f : ℝ → Smooth)
    (hf : ContDiff ℝ ∞ (fun p : ℝ × Plane => (f p.1).val p.2)) :
    ∃ g : ℝ → Smooth, ContDiff ℝ ∞ (fun p : ℝ × Plane => (g p.1).val p.2) ∧
      (∀ t x, HasDerivAt (fun r => (f r).val x) ((g t).val x) t) ∧
      ∀ t, HasDerivAt (fun r => ofSmooth dom m (f r)) (ofSmooth dom m (g t)) t := by
  let F := fun p : ℝ × Plane => (f p.1).val p.2
  let G := fun p => fderiv ℝ F p (1,0)
  have hg : ContDiff ℝ ∞ G := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let g := fun t => (⟨fun x => G (t,x), hg.comp
    ((contDiff_const (c := t)).prodMk contDiff_id)⟩ : Smooth)
  have hd (t : ℝ) (x : Plane) : HasDerivAt (fun r => (f r).val x) ((g t).val x) t := by
    change HasDerivAt (F ∘ (fun r => (r,x))) (fderiv ℝ F (t,x) (1,0)) t
    exact (hf.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  refine ⟨g,hg,hd,?_⟩
  let u := fun t => ofSmooth dom m (f t)
  let d := fun t => ofSmooth dom m (g t)
  have hc : Continuous d := (jet_continuous dom m g hg).subtype_mk _
  have hs (v : Smooth) : scalar dom m (ofSmooth dom m v) = read dom (smooth v).continuous :=
    Lp.ext ((scalar_ae dom m v).trans (read_ae dom (smooth v).continuous).symm)
  have hp (t : ℝ) : HasDerivAt (fun r => scalar dom m (u r)) (scalar dom m (d t)) t := by
    simp only [u,d,hs]
    exact read_derivative dom (fun r => (smooth (f r)).continuous)
      (fun r => (smooth (g r)).continuous) hg.continuous hd t
  have he : u = fun t => u 0 + ∫ r in (0:ℝ)..t, d r := by
    funext t
    apply scalar_injective dom m
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hp r) (((scalar dom m).continuous.comp hc).intervalIntegrable 0 t)
    rw [map_add, ← (scalar dom m).intervalIntegral_comp_comm (hc.intervalIntegrable 0 t), hi]
    abel
  intro t
  change HasDerivAt u (d t) t
  rw [he]
  exact (derivative_primitive hc t).const_add _

theorem smooth_lift (m : ℕ) (f : ℝ → Smooth)
    (hf : ContDiff ℝ ∞ (fun p : ℝ × Plane => (f p.1).val p.2)) :
    ContDiff ℝ ∞ (fun t => ofSmooth dom m (f t)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (jet_continuous dom m f hf).subtype_mk _
  | succ n ih =>
    obtain ⟨g,hg,_,hd⟩ := smooth_tangent dom m f hf
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt,by simp,?_⟩
    rw [show deriv (fun t => ofSmooth dom m (f t)) =
      (fun t => ofSmooth dom m (g t)) from funext fun t => (hd t).deriv]
    exact ih g hg

end Planar.Linearised.Wall.Sobolev
