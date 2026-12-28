module

public import SingleControl.PulseMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The elliptic estimate in a collar

At a maximum after subtraction of a function of depth the Laplacian
is bounded by the second derivative of the comparison function plus
the signed curvature coefficient times its first derivative.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ K : ℝ} {A E : Set Plane} {ψ : Plane → ℝ} {f : Frame L}

structure Twice (A : Set Plane) (ψ : Plane → ℝ) : Prop where
  cont : ContinuousOn ψ A
  first : ∀ x ∈ interior A, DifferentiableAt ℝ ψ x
  second : ∀ x ∈ interior A, DifferentiableAt ℝ (fderiv ℝ ψ) x

lemma Twice.at_max (hψ : Twice A ψ) {x : Plane} (hx : x ∈ interior A)
    (hm : IsMaxOn ψ A x) : laplace ψ x ≤ 0 := by
  have h := hm.isLocalMax (mem_interior_iff_mem_nhds.mp hx)
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ y := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy using hψ.first y hy
  exact add_nonpos (hessian_nonpos h hd (hψ.second x hx) _)
    (hessian_nonpos h hd (hψ.second x hx) _)

lemma second_local {v g : ℝ → ℝ} {x w : ℝ}
    (hm : IsLocalMax v x) (hd : ∀ᶠ y in 𝓝 x, HasDerivAt v (g y) y)
    (hdd : HasDerivAt g w x) : g x = 0 ∧ w ≤ 0 := by
  have hg := hm.hasDerivAt_eq_zero hd.self_of_nhds
  refine ⟨hg,le_of_not_gt fun hp => ?_⟩
  have h₁ := (hasDerivAt_iff_tendsto_slope_left_right.mp hdd).2.eventually (lt_mem_nhds hp)
  have h₂ := hd.filter_mono (nhdsWithin_le_nhds (s := Ioi x))
  have h₃ := (show ∀ᶠ y in 𝓝 x, v y ≤ v x from hm).filter_mono
    (nhdsWithin_le_nhds (s := Ioi x))
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((h₁.and h₂).and h₃)
  have h : ∀ y ∈ Icc x r, HasDerivAt v (g y) y := by
    intro y hy
    rcases hy.1.eq_or_lt with he|hl
    · rw [← he]
      exact hd.self_of_nhds
    · exact (hr' ⟨hl,hy.2⟩).1.2
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope v g hr.out
    (fun y hy => (h y hy).continuousAt.continuousWithinAt)
    (fun y hy => h y (Ioo_subset_Icc_self hy))
  have hs : 0 < slope g x y := (hr' (Ioo_subset_Ioc_self hy)).1.1
  rw [slope_def_field,hg,sub_zero,he] at hs
  exact hs.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr' (right_mem_Ioc.mpr hr.out)).2)
      (sub_nonneg.mpr hr.out.le)) (sub_nonneg.mpr hy.1.le))

namespace Tube
variable (T : Tube f A E δ)
include T

set_option maxHeartbeats 600000 in
private lemma tangent_critical (hψ : Twice A ψ) {s d : ℝ} (hd : d ∈ Ioo 0 δ)
    (hm : ∀ x, ψ (f.chart x d) ≤ ψ (f.chart s d)) :
    fderiv ℝ ψ (f.chart s d) (f.J s d • f.T s) = 0 ∧
    Hess ψ (f.chart s d) (f.J s d • f.T s) (f.J s d • f.T s) +
      fderiv ℝ ψ (f.chart s d) ((-(deriv f.k s)*d) • f.T s +
        f.J s d • ((-f.k s) • f.n s)) ≤ 0 := by
  let G := fun y => fderiv ℝ ψ (f.chart y d) (f.J y d • f.T y)
  have hx (x : ℝ) := T.inner x d ⟨hd.1,by linarith [hd.1,hd.2]⟩
  refine second_local (v := fun y => ψ (f.chart y d)) (g := G) (x := s)
    (Eventually.of_forall hm) (.of_forall fun y => ?_) ?_
  · exact (hψ.first _ (hx y)).hasFDerivAt.comp_hasDerivAt (f := fun y => f.chart y d)
      y (f.ds y d)
  · exact ((hψ.second _ (hx s)).hasFDerivAt.comp_hasDerivAt
      (f := fun y => f.chart y d) s (f.ds s d)).clm_apply (f.dss s d)

private lemma normal_critical (hψ : Twice A ψ) {s d : ℝ} (hd : d ∈ Ioo 0 δ)
    {u v : ℝ → ℝ} {w : ℝ} (hu : ∀ y, HasDerivAt u (v y) y) (hv : HasDerivAt v w d)
    (hm : IsMaxOn (fun y => ψ (f.chart s y)-u y) (Icc 0 δ) d) :
    fderiv ℝ ψ (f.chart s d) (-f.n s) - v d = 0 ∧
    Hess ψ (f.chart s d) (-f.n s) (-f.n s) - w ≤ 0 := by
  let G := fun y => fderiv ℝ ψ (f.chart s y) (-f.n s) - v y
  have hx (y : ℝ) (hy : y ∈ Ioo 0 δ) := T.inner s y ⟨hy.1,by linarith [hy.1,hy.2]⟩
  refine second_local (g := G) (hm.isLocalMax (Icc_mem_nhds hd.1 hd.2)) ?_ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hd] with y hy
    exact ((hψ.first _ (hx y hy)).hasFDerivAt.comp_hasDerivAt y (f.dd s y)).sub (hu y)
  · have hh := ((hψ.second _ (hx d hd)).hasFDerivAt.comp_hasDerivAt d
      (f.dd s d)).clm_apply (hasDerivAt_const d (-f.n s))
    rw [map_zero,add_zero] at hh
    exact hh.sub hv

theorem critical (hψ : Twice A ψ) {s d : ℝ} (hd : d ∈ Ioo 0 δ)
    {u v : ℝ → ℝ} {w : ℝ} (hu : ∀ y, HasDerivAt u (v y) y) (hv : HasDerivAt v w d)
    (hm : IsMaxOn (fun y => ψ (f.chart s y)-u y) (Icc 0 δ) d)
    (ht : ∀ x, ψ (f.chart x d) ≤ ψ (f.chart s d)) :
    laplace ψ (f.chart s d) ≤ w + f.gamma s d * v d := by
  have hj := T.regular s d ⟨hd.1.le,by linarith [hd.1,hd.2]⟩
  obtain ⟨hs,hss⟩ := T.tangent_critical hψ hd ht
  obtain ⟨hz,hzz⟩ := T.normal_critical hψ hd hu hv hm
  simp only [map_smul,map_add,map_neg,smul_apply,neg_apply,smul_eq_mul] at hs hss hz hzz
  have hs' := (mul_eq_zero.mp hs).resolve_left hj.ne'
  have hz' : fderiv ℝ ψ (f.chart s d) (f.n s) = -v d := by linarith
  rw [hs',hz'] at hss
  rw [laplace,← f.trace_identity _ s,Frame.gamma]
  rw [add_comm w]
  rw [neg_neg] at hzz
  refine add_le_add ?_ (sub_nonpos.mp hzz)
  field_simp
  apply le_of_mul_le_mul_left _ hj
  linarith

end Tube
end SingleControl.Pulse.Cartesian
