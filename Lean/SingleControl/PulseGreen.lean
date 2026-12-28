module

public import SingleControl.PulseSlices
import Mathlib.Tactic.Ring

/-!
# Cartesian Green identity

No regularity of the frontier is required for the identity below. The
functions are globally smooth and the test vanishes at the frontier.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary.Spatial (Plane)

variable {A : Set Plane} {ψ φ : Plane → ℝ}

theorem interior_integrable (ha : IsCompact A) {g : Plane → ℝ} (hg : Continuous g) :
    IntegrableOn g (interior A) :=
  (hg.continuousOn.integrableOn_compact ha).mono_set interior_subset

private theorem integrate_line (ha : IsCompact A) (hf : ContDiff ℝ 1 φ)
    (hz : ∀ z ∈ frontier A, φ z = 0) (w : Plane) (l : ℝ → Plane)
    (hl : ∀ t, HasDerivAt l w t) (hb : ∀ t, ‖t‖ ≤ ‖l t‖) :
    ∫ t, (interior A).indicator (fun x => fderiv ℝ φ x w) (l t) = 0 := by
  let S := l ⁻¹' interior A
  have hc : Continuous l := continuous_iff_continuousAt.mpr fun t => (hl t).continuousAt
  have ho : IsOpen S := isOpen_interior.preimage hc
  obtain ⟨R,hR⟩ := ha.exists_bound_of_continuousOn (continuous_id' (X := Plane)).continuousOn
  have hbound (t) (ht : t ∈ S) : |t| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (hb t).trans (hR _ (interior_subset ht))
  have hbl : BddBelow S := ⟨-R,fun t ht => (abs_le.mp (hbound t ht)).1⟩
  have hbu : BddAbove S := ⟨R,fun t ht => (abs_le.mp (hbound t ht)).2⟩
  have hm : MapsTo l S A := fun _ hx => interior_subset hx
  have hfront : MapsTo l (frontier S) (frontier A) := by
    intro t ht
    refine ⟨hm.closure hc ht.1,?_⟩
    intro hi
    exact ht.2 (by rw [ho.interior_eq]; exact hi)
  simp_rw [← Set.indicator_comp_right l]
  rw [integral_indicator ho.measurableSet]
  exact integrate_open_slice ho hbl hbu
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hc)
    (fun t => ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hl t))
    (fun t ht => hz _ (hfront ht))

theorem integrate_axis (ha : IsCompact A) (hf : ContDiff ℝ 1 φ)
    (hz : ∀ z ∈ frontier A, φ z = 0) (w : Plane) (hw : w = (1,0) ∨ w = (0,1)) :
    ∫ x in interior A, fderiv ℝ φ x w = 0 := by
  have hgi := (integrable_indicator_iff isOpen_interior.measurableSet).mpr
    (interior_integrable ha ((hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := w))))
  rw [← integral_indicator isOpen_interior.measurableSet, Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.volume_eq_prod ℝ ℝ] at hgi
  rcases hw with rfl | rfl
  · rw [integral_prod_symm _ hgi]
    have h (a : ℝ) := integrate_line ha hf hz (1,0) (fun t => (t,a))
      (fun t => (hasDerivAt_id' t).prodMk (hasDerivAt_const t a)) (fun t => norm_fst_le (t,a))
    simp_rw [h, integral_zero]
  · rw [integral_prod _ hgi]
    have h (a : ℝ) := integrate_line ha hf hz (0,1) (fun t => (a,t))
      (fun t => (hasDerivAt_const t a).prodMk (hasDerivAt_id' t)) (fun t => norm_snd_le (a,t))
    simp_rw [h, integral_zero]

private theorem axis_parts (ha : IsCompact A) (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ)
    (hz : ∀ z ∈ frontier A, ψ z = 0) (w : Plane) (hw : w = (1,0) ∨ w = (0,1)) :
    ∫ x in interior A, fderiv ℝ ψ x w * fderiv ℝ φ x w + ψ x * Hess φ x w w = 0 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hf : ContDiff ℝ 1 (fun x => ψ x * fderiv ℝ φ x w) :=
    (hψ.of_le (by norm_num)).mul (hd.clm_apply contDiff_const)
  have he := integrate_axis ha hf (fun z h => by simp [hz z h]) w hw
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with x
  have h1 := (hψ.differentiable (by norm_num) x).hasFDerivAt
  have h2 := (hd.differentiable one_ne_zero x).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  change _ = fderiv ℝ (ψ * fun z => fderiv ℝ φ z w) x w
  rw [(h1.mul h2).fderiv]
  simp [Hess,add_comm,mul_comm]

def gradPair (ψ φ : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ ψ x (1,0) * fderiv ℝ φ x (1,0) + fderiv ℝ ψ x (0,1) * fderiv ℝ φ x (0,1)

theorem green (ha : IsCompact A) (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ)
    (hz : ∀ z ∈ frontier A, ψ z = 0) :
    (∫ x in interior A, gradPair ψ φ x) = -(∫ x in interior A, ψ x * laplace φ x) := by
  have hdc (w : Plane) : Continuous (fun x => fderiv ℝ ψ x w) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfc (w : Plane) : Continuous (fun x => fderiv ℝ φ x w) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hhc (w : Plane) : Continuous (fun x => Hess φ x w w) :=
    (((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const
  have h (w : Plane) (hw : w = (1,0) ∨ w = (0,1)) := axis_parts ha hψ hφ hz w hw
  have h1 := h _ (Or.inl rfl)
  have h2 := h _ (Or.inr rfl)
  have hg (w : Plane) : IntegrableOn (fun x => fderiv ℝ ψ x w * fderiv ℝ φ x w) (interior A) :=
    interior_integrable ha ((hdc _).mul (hfc _))
  have hh (w : Plane) : IntegrableOn (fun x => ψ x * Hess φ x w w) (interior A) :=
    interior_integrable ha (hψ.continuous.mul (hhc _))
  rw [integral_add (hg _) (hh _)] at h1 h2
  unfold gradPair laplace
  simp_rw [mul_add]
  rw [integral_add (hg _) (hg _),integral_add (hh _) (hh _)]
  exact eq_neg_of_add_eq_zero_left ((add_add_add_comm _ _ _ _).trans (by rw [h1,h2,add_zero]))

end SingleControl.Pulse.Cartesian
