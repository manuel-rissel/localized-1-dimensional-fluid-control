module

public import Planar.Interior
public import Boundary.CurlViscous
public import Boundary.StrongDependence

/-!
# Vorticity comparison for a short pulse

Subtract the prescribed primitive times the profile before taking the
energy identity. The bound is independent of the derivative of the
primitive. A second, constant scalar test serves as the local reference.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

/-- A smooth compactly supported solenoidal jet has test vorticity. -/
theorem curl_test_mem (dom : Domain Ω Γ) {φ : Plane → Vec}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hd : ∀ x, divergence φ x = 0)
    {w : X Ω} (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] φ) :
    curl Ω w ∈ TestSpace Ω := by
  obtain ⟨v,hv,hD⟩ := test_jet dom.isOpen hφ hk hs hd
  rw [val_injective dom.isOpen (Lp.ext (hw.trans hv.symm))]
  let d (i j : Fin 2) (y : Plane) := fderiv ℝ φ y (axis i) j
  have hs' (i j : Fin 2) : tsupport (d i j) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro y hy
    apply tsupport_fderiv_subset ℝ
    apply subset_tsupport
    intro he
    apply hy
    simp [d,he]
  have hc (i j : Fin 2) : ContDiff ℝ ∞ (d i j) := by
    let e : Vec →L[ℝ] ℝ := PiLp.proj 2 _ j
    exact e.contDiff.comp ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have ht : tsupport (d 0 1 - d 1 0) ⊆ tsupport φ :=
    (tsupport_sub _ _).trans (union_subset (hs' 0 1) (hs' 1 0))
  refine ⟨d 0 1 - d 1 0, (hc 0 1).sub (hc 1 0),hk.of_isClosed_subset
    (isClosed_tsupport _) ht,ht.trans hs,?_⟩
  filter_upwards [curlJet_ae Ω v.val,hD 0,hD 1] with y hy h₀ h₁
  refine Eq.trans ?_ hy.symm
  change d 0 1 y - d 1 0 y = v.val (Fin.succ 0) y 1 - v.val (Fin.succ 1) y 0
  rw [h₀,h₁]

private theorem test_impulse (v : X Ω) (q : TestSpace Ω) :
    ⟪q.val,curl Ω v⟫_ℝ = ⟪testGrad Ω q,turnField Ω (val Ω v)⟫_ℝ := by
  have he := curl_force _ ((curl_agrees v _).mpr rfl) q
  apply neg_injective
  refine he.symm.trans ?_
  rw [forcePair,L2.inner_def,← integral_neg]
  have hr := representative_represents q
  have hg : ⇑(testGrad Ω q) =ᵐ[volume.restrict Ω] gradient (representative Ω q) :=
    gradTest_ae Ω _ hr.1 hr.2.1
  apply integral_congr_ae
  filter_upwards [hg,turnField_ae (val Ω v)] with y hy hv
  change ⟪val Ω v y, turn _⟫_ℝ = -⟪testGrad Ω q y, turnField Ω (val Ω v) y⟫_ℝ
  rw [hy,hv,inner_turn,real_inner_comm]

theorem primitive_flux (w : X Ω) (v : Scalar Ω) {g α : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (α t) t) (ha : Continuous α) :
    WeakFlux T (fun t => v + g t • curl Ω w)
      (fun t => α t • turnField Ω (val Ω w)) := by
  intro q t ht
  rw [add_sub_add_left_eq_sub,← sub_smul,real_inner_smul_right,
    intervalIntegral.integral_smul_const,real_inner_smul_right,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hg r)
      (ha.intervalIntegrable _ _),test_impulse]

theorem graph (q : TestSpace Ω) : DirichletGraph q.val (testGrad Ω q) :=
  ⟨fun _ => q,tendsto_const_nhds,tendsto_const_nhds⟩


private theorem young_three (hν : 0 < ν) (D A G f : H Ω) :
    2 * ⟪D, A - ν • (D+G) + turnField Ω f⟫_ℝ ≤
    (3/ν) * (‖A‖^2 + (ν * ‖G‖)^2) + (3/ν) * ‖f‖^2 := by
  have h₁ := (le_abs_self _).trans (abs_real_inner_le_norm D A)
  have h₂ := (neg_le_abs _).trans (abs_real_inner_le_norm D G)
  have h₃ := (le_abs_self _).trans (abs_real_inner_le_norm D (turnField Ω f))
  rw [turnField_norm] at h₃
  rw [inner_add_right,inner_sub_right,real_inner_smul_right,inner_add_right,
    real_inner_self_eq_norm_sq]
  apply le_of_mul_le_mul_left _ hν
  have h4 := mul_le_mul_of_nonneg_left h₂ hν.le
  have h5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h4) h₃) hν.le
  rw [mul_add ν ((3 / ν) * _),← mul_assoc,← mul_assoc ν (3 / ν),mul_div_cancel₀ _ hν.ne',← mul_assoc ν (3 / ν),mul_div_cancel₀ _ hν.ne']
  linarith only [h5,sq_nonneg (ν*‖D‖-3*‖A‖),sq_nonneg (ν*‖D‖-3*(ν*‖G‖)),
    sq_nonneg (ν*‖D‖-3*‖f‖),sq_nonneg (ν*‖D‖)]

private theorem reduce_advect (dom : Domain Ω Γ) (u : X Ω)
    {G : H Ω} (hu : DirichletGraph (curl Ω u) G) (q : TestSpace Ω) :
    ⟪G-testGrad Ω q,advect u (curl Ω u)⟫_ℝ = ⟪G-testGrad Ω q,advect u q.val⟫_ℝ := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  have he : advect u (curl Ω u - q.val) = advect u (curl Ω u) - advect u q.val := by
    apply Lp.ext
    filter_upwards [advect_ae l u (hu.sub (graph q)),advect_ae l u hu,
      advect_ae l u (graph q),Lp.coeFn_sub (curl Ω u) q.val,
      Lp.coeFn_sub (advect u (curl Ω u)) (advect u q.val)] with y hy hu hq hs hd
    rw [hy,hs,hd,Pi.sub_apply,Pi.sub_apply,hu,hq,sub_smul]
  have h := dom.advect_cancel u (hu.sub (graph q))
  rwa [he,inner_sub_right,sub_eq_zero] at h

/-- A uniform bound for the curl power while the shifted solution
remains in a fixed ball. The reference test is allowed to move on
a bounded line segment. -/
theorem power (dom : Domain Ω Γ) (hν : 0 < ν) (p q : TestSpace Ω) (M r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, |a| ≤ M → ∀ (u : X Ω) (G f : H Ω),
      DirichletGraph (curl Ω u) G → ‖curl Ω u - (q + a • p).val‖ ≤ r →
      2 * ⟪G - testGrad Ω (q+a • p),curlFlux ν u G f⟫_ℝ ≤ C + (3/ν) * ‖f‖^2 := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  have hK := l.nonneg
  let J := (reconstruction dom.curl_bijective).toContinuousLinearMap
  let A (a : ℝ) := ‖q.val + a • p.val‖
  let B (a : ℝ) := ‖testGrad Ω q + a • testGrad Ω p‖
  let D (a : ℝ) := (K * ‖curl Ω‖) * (‖J‖ * (r + A a))^2 *
    (1 + ladyConstant^2 * A a^2 * B a^2)
  let U (a : ℝ) := (3/ν) * (D a + (ν * B a)^2)
  have hc : Continuous U := by unfold U D A B; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro a ha u G f hu hr
  let v := q + a • p
  have hA : ‖v.val‖ = A a := rfl
  have hB : ‖testGrad Ω v‖ = B a := by rw [show v = _ from rfl, map_add,map_smul]
  have hu₁ : ‖u‖ ≤ ‖J‖ * (r + A a) := calc
    ‖u‖ = ‖J (curl Ω u)‖ := by simp [J]
    _ ≤ _ := (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_norm_sub_add (curl Ω u) v.val).trans (add_le_add hr hA.le)) (norm_nonneg J))
  have hs : scalarFour v.val ^ 2 ≤ 1 + ladyConstant ^ 2 * A a ^ 2 * B a ^ 2 := by
    rw [← hA,← hB]
    nlinarith only [(graph v).lady, sq_nonneg (scalarFour v.val ^ 2 - 1)]
  have hd : ‖advect u v.val‖^2 ≤ D a := by
    refine (advect_sq l u (graph v)).trans ?_
    rw [mul_assoc (K * ‖curl Ω‖) ‖val Ω u‖]
    have hb : ‖val Ω u‖ * ‖u‖ ≤ (‖J‖ * (r+A a))^2 := by
      rw [sq]
      exact mul_le_mul ((norm_val_le Ω u).trans hu₁) hu₁ (norm_nonneg _) ((norm_nonneg _).trans hu₁)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hs (sq_nonneg _) (by positivity)
  have hL : U a ≤ max 0 C := (le_abs_self _).trans
    ((hC a (abs_le.mp ha)).trans (le_max_right _ _))
  have hy := young_three hν (G-testGrad Ω v) (advect u v.val) (testGrad Ω v) f
  rw [sub_add_cancel,hB] at hy
  apply le_trans _ (add_le_add hL le_rfl)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hd le_rfl) (by positivity : 0 ≤ 3/ν)) le_rfl)
  rw [curlFlux,inner_add_right,inner_sub_right,reduce_advect dom u hu v]
  rwa [inner_add_right,inner_sub_right] at hy

end Planar.Interior.Seed
