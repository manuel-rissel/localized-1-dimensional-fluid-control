module

public import SingleControl.PulsePlanePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Translation and uniqueness of passive packets

A solution with the same radius and data can be moved to any slot end
time. The terminal value is independent of the chosen classical solution.
Thus a single scalar error function of the radius suffices for a train.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ e ρ : ℝ} {A E : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {a b : ℝ → ℝ} {u v : Flow}

def shift (u : Flow) (e : ℝ) : Flow := fun t x => u (t-e) x

lemma ClassicalFlow.translate (h : ClassicalFlow A Y b 0 ρ u) (e : ℝ) :
    ClassicalFlow A Y b e ρ (shift u e) where
  cont := h.cont.comp (show Continuous (fun p : ℝ × Plane => (p.1-e,p.2)) by fun_prop).continuousOn
    (fun p hp => ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2⟩)
  init x hx := by rw [shift,show e-ρ^2-e = 0-ρ^2 by ring]; exact h.init x hx
  first t ht x hx := h.first _ ⟨by linarith [ht.1],by linarith [ht.2]⟩ x hx
  second t ht x hx := h.second _ ⟨by linarith [ht.1],by linarith [ht.2]⟩ x hx
  pde t ht x hx := by
    have hd := h.pde (t-e) ⟨by linarith [ht.1],by linarith [ht.2]⟩ x hx
    simpa only [shift,phase,sub_zero,mul_one] using!
      hd.comp t ((hasDerivAt_id' t).sub_const e)

lemma BoundaryData.translate (h : BoundaryData f u a b 0 ρ) (e : ℝ) :
    BoundaryData f (shift u e) a b e ρ := by
  intro t ht x
  simpa only [shift,phase,sub_zero] using h (t-e) ⟨by linarith [ht.1],by linarith [ht.2]⟩ x

private lemma local_sub (h : ClassicalFlow A Y b e ρ u) (k : ClassicalFlow A Y b e ρ v)
    {t : ℝ} (ht : t ∈ Ioo (e-ρ^2) e) {x : Plane} (hx : x ∈ interior A) :
    fderiv ℝ ((u-v) t) =ᶠ[𝓝 x] fderiv ℝ (u t) - fderiv ℝ (v t) := by
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  exact (h.first _ ht y hy).hasFDerivAt.sub (k.first _ ht y hy).hasFDerivAt |>.fderiv

lemma ClassicalFlow.sub (h : ClassicalFlow A Y b e ρ u) (k : ClassicalFlow A Y b e ρ v) :
    ClassicalFlow A Y b e ρ (u-v) where
  cont := h.cont.sub k.cont
  init x hx := by simp [h.init x hx,k.init x hx]
  first t ht x hx := (h.first t ht x hx).sub (k.first t ht x hx)
  second t ht x hx :=
    ((h.second t ht x hx).sub (k.second t ht x hx)).congr_of_eventuallyEq (local_sub h k ht hx)
  pde t ht x hx := by
    have hh := local_sub h k ht hx
    have hc := ((h.second t ht x hx).hasFDerivAt.sub (k.second t ht x hx).hasFDerivAt).fderiv
    refine ((h.pde t ht x hx).sub (k.pde t ht x hx)).congr_deriv ?_
    unfold laplace Hess
    rw [hh.fderiv_eq,hc,hh.self_of_nhds]
    simp only [Pi.sub_apply,sub_apply]
    ring

lemma Tube.unique (T : Tube f A E δ)
    (h : ClassicalFlow A Y b e ρ u) (k : ClassicalFlow A Y b e ρ v)
    (hu : BoundaryData f u a b e ρ) (hv : BoundaryData f v a b e ρ)
    {t : ℝ} (ht : t ∈ Icc (e-ρ^2) e) {x : Plane} (hx : x ∈ A) :
    u t x = v t x := by
  have hh : ∀ t ∈ Icc (e-ρ^2) e, ∀ y ∈ frontier A, |(u-v) t y| ≤ 0 := by
    rw [T.wall]
    rintro t ht _ ⟨s,rfl⟩
    simp [hu t ht s,hv t ht s]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((h.sub k).bound T.compact le_rfl hh ht hx))

theorem Tube.end_eq (T : Tube f A E δ)
    (h : ClassicalFlow A Y b e ρ u) (k : ClassicalFlow A Y b 0 ρ v)
    (hu : BoundaryData f u a b e ρ) (hv : BoundaryData f v a b 0 ρ) (ξ : Plane → ℝ) :
    (∫ x in interior A, u e x * ξ x) = ∫ x in interior A, v 0 x * ξ x := by
  refine setIntegral_congr_fun isOpen_interior.measurableSet ?_
  intro x hx
  have hh := T.unique h (k.translate e) hu (hv.translate e)
    ⟨sub_le_self e (sq_nonneg _),le_rfl⟩ (interior_subset hx)
  simpa [shift] using congrArg (fun y => y * ξ x) hh

end SingleControl.Pulse.Cartesian
