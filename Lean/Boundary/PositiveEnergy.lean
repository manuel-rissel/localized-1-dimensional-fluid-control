module
public import Boundary.ConvexChain
public import Boundary.Balance

/-!
# Testing a weak inequality with its positive part

The gradient of the positive part can be chosen at each time at which
the supporting inequality is used. Only the full gradient needs to
belong to a Bochner space.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω : Set Plane} {S : ℝ} {z : ℝ → Scalar Ω} {A W : ℝ → H Ω}

theorem positive_support (u v : Scalar Ω) :
    2 * ⟪Lp.posPart u, v - u⟫_ℝ ≤ ‖Lp.posPart v‖^2 - ‖Lp.posPart u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    L2.inner_def, L2.inner_def, L2.inner_def, ← integral_const_mul,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_mono_ae ((L2.integrable_inner _ _).const_mul _)
    ((L2.integrable_inner _ _).sub (L2.integrable_inner _ _))
  filter_upwards [Lp.coeFn_posPart u,Lp.coeFn_posPart v,Lp.coeFn_sub v u]
    with x hu hv h
  simp only [hu,hv,h,Pi.sub_apply,Real.inner_apply]
  rcases le_total (u x) 0 with ha | ha
  · rw [max_eq_right ha]
    nlinarith [sq_nonneg (max (v x) 0)]
  rw [max_eq_left ha]
  rcases le_total (v x) 0 with hb | hb
  · rw [max_eq_right hb]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hb]
  rw [max_eq_left hb]
  nlinarith [sq_nonneg (v x - u x)]

theorem WeakFlux.positive_energy (hw : WeakFlux S z A) (hS : 0 ≤ S)
    (hz : ContinuousOn z (Icc 0 S)) (hA : MemLp A 2 (volume.restrict (Icc 0 S)))
    (hW : MemLp W 2 (volume.restrict (Icc 0 S)))
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 S), ∃ P : H Ω,
      DirichletGraph (Lp.posPart (z t)) P ∧ ‖P‖ ≤ ‖W t‖ ∧ ⟪P,A t⟫_ℝ ≤ 0) :
    ‖Lp.posPart (z S)‖^2 ≤ ‖Lp.posPart (z 0)‖^2 := by
  apply EnergyChain.decreasing hS ((Lp.continuous_posPart.comp_continuousOn hz).norm.pow 2)
    hA (hW.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
  filter_upwards [hp,ae_restrict_mem measurableSet_Icc] with t ht hmem
  obtain ⟨P,hP,hb,h⟩ := ht
  refine ⟨P,pow_le_pow_left₀ (norm_nonneg _) hb 2,h,fun u hu => ?_⟩
  rw [inner_sub_right,←hw.graph hP hu,←hw.graph hP hmem,←inner_sub_right,
    sub_sub_sub_cancel_right]
  exact positive_support (z t) (z u)

theorem WeakFlux.nonpositive (hw : WeakFlux S z A) (hS : 0 ≤ S)
    (hz : ContinuousOn z (Icc 0 S)) (hA : MemLp A 2 (volume.restrict (Icc 0 S)))
    (hW : MemLp W 2 (volume.restrict (Icc 0 S)))
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 S), ∃ P : H Ω,
      DirichletGraph (Lp.posPart (z t)) P ∧ ‖P‖ ≤ ‖W t‖ ∧ ⟪P,A t⟫_ℝ ≤ 0)
    (hi : ∀ᵐ x ∂volume.restrict Ω, z 0 x ≤ 0) :
    ∀ᵐ x ∂volume.restrict Ω, z S x ≤ 0 := by
  have h0 : Lp.posPart (z 0) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart (z 0),Lp.coeFn_zero ℝ 2 (volume.restrict Ω),hi]
      with x ha hb hc
    exact (ha.trans (max_eq_right hc)).trans hb.symm
  have hh := hw.positive_energy hS hz hA hW hp
  rw [h0,norm_zero] at hh
  have he : Lp.posPart (z S) = 0 :=
    norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq hh le_rfl) (norm_nonneg _))
  have ht := Lp.coeFn_posPart (z S)
  rw [he] at ht
  filter_upwards [ht,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x h h'
  exact (le_max_left _ _).trans_eq (h.symm.trans h')

end LocalizedBoundary
