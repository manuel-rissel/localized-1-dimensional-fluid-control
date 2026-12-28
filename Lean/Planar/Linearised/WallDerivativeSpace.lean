module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallMultiplier

/-! # Restriction to lower order and spatial differentiation in the fluid

In the jet norm the directional derivative from Hᵐ⁺¹ to Hᵐ has norm
at most the length of the direction. Its scalar component is the
corresponding weak derivative, with no restriction at the wall.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.DifferentiatedPullback (jetEnergy jetEnergy_mono)
open scoped ContDiff
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 600000

private theorem right_inverse {U W : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (J : U →ₗ[ℝ] W) (hj : Function.Surjective J) :
    ∃ g : W →ₗ[ℝ] U, J.comp g = LinearMap.id :=
  J.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hj)

theorem extension_to (m n : ℕ) (T : Smooth →ₗ[ℝ] Smooth) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ v, ‖jet dom n (T v)‖ ≤ C * ‖jet dom m v‖) :
    ∃ R : State dom m →L[ℝ] State dom n,
      ‖R‖ ≤ C ∧ ∀ v, R (ofSmooth dom m v) = ofSmooth dom n (T v) := by
  let J := jet dom m
  let F := ofSmooth dom n
  obtain ⟨g,hg⟩ := right_inverse J.rangeRestrict (onto dom m)
  have he (x : J.range) : J (g x) = x.val :=
    congrArg Subtype.val (LinearMap.ext_iff.mp hg x)
  let L := (F.comp (T.comp g)).mkContinuous C (fun x => by
    change ‖jet dom n (T (g x))‖ ≤ C * ‖x‖
    have h : ‖jet dom n (T (g x))‖ ≤ C * ‖J (g x)‖ := hb _
    rwa [he] at h)
  let e := (inclusion dom m).toContinuousLinearMap
  let R := L.extend e
  have hr (v : Smooth) : R (ofSmooth dom m v) = F (T v) := by
    have hh : R (ofSmooth dom m v) = F (T (g (J.rangeRestrict v))) :=
      L.extend_eq (e := e) (inclusion_dense dom m) (inclusion dom m).isometry.isUniformInducing _
    rw [hh]
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub]
    apply norm_le_zero_iff.mp
    apply (hb _).trans
    rw [map_sub,he]
    change C * ‖J v - J v‖ ≤ 0
    simp
  refine ⟨R,ContinuousLinearMap.opNorm_le_bound _ hc ?_,hr⟩
  intro x
  refine (dense dom m).induction_on x (isClosed_le R.continuous.norm
    (continuous_const.mul continuous_norm)) ?_
  intro v
  rw [hr]
  exact hb v

theorem lower_exists (m n : ℕ) (h : m ≤ n) :
    ∃ L : State dom n →L[ℝ] State dom m, ‖L‖ ≤ 1 ∧
      ∀ v, L (ofSmooth dom n v) = ofSmooth dom m v := by
  apply extension_to dom n m LinearMap.id zero_le_one
  intro v
  rw [LinearMap.id_apply,one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [jet_norm_sq,jet_norm_sq]
  exact jetEnergy_mono _ _ h

def lower (m n : ℕ) (h : m ≤ n) : State dom n →L[ℝ] State dom m :=
  (lower_exists dom m n h).choose

theorem lower_smooth (m n : ℕ) (h : m ≤ n) (v : Smooth) :
    lower dom m n h (ofSmooth dom n v) = ofSmooth dom m v :=
  (lower_exists dom m n h).choose_spec.2 v

theorem scalar_lower (m n : ℕ) (h : m ≤ n) (v : State dom n) :
    scalar dom m (lower dom m n h v) = scalar dom n v := by
  refine (dense dom n).induction_on v ?_ ?_
  · exact isClosed_eq ((scalar dom m).continuous.comp (lower dom m n h).continuous)
      (scalar dom n).continuous
  · intro w
    rw [lower_smooth]
    exact Lp.ext ((scalar_ae dom m w).trans (scalar_ae dom n w).symm)

def differentiate (e : Plane) : Smooth →ₗ[ℝ] Smooth where
  toFun v := ⟨fun x => fderiv ℝ v.val x e,
    ((smooth v).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L e)
      (fderiv_add ((smooth u).differentiable (by simp) x)
        ((smooth v).differentiable (by simp) x))
  map_smul' c v := by
    apply Subtype.ext
    funext x
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L e)
      (fderiv_const_smul ((smooth v).differentiable (by simp) x) c)

theorem differentiate_bound (m : ℕ) (e : Plane) (v : Smooth) :
    ‖jet dom m (differentiate e v)‖ ≤ ‖e‖ * ‖jet dom (m+1) v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,jet_norm_sq,jet_norm_sq,jetEnergy,jetEnergy,
    Finset.sum_range_succ' (n := m+1),mul_add]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← integral_const_mul]
  apply integral_mono (jet_integrable dom _ _) ((jet_integrable dom v (j+1)).const_mul _)
  intro x
  have h := norm_iteratedFDeriv_clm_apply_const (c := e)
    ((smooth v).fderiv_right (m := ∞) (by simp)).contDiffAt
    (x := x) (by simp : (j:ℕ∞ω) ≤ ∞)
  rw [norm_iteratedFDeriv_fderiv] at h
  simpa only [mul_pow] using! pow_le_pow_left₀ (norm_nonneg _) h 2

def partialD (m : ℕ) (e : Plane) : State dom (m+1) →L[ℝ] State dom m :=
  (extension_to dom (m+1) m (differentiate e) (norm_nonneg e) (differentiate_bound dom m e)).choose

theorem partialD_smooth (m : ℕ) (e : Plane) (v : Smooth) :
    partialD dom m e (ofSmooth dom (m+1) v) = ofSmooth dom m (differentiate e v) :=
  (extension_to dom (m+1) m (differentiate e) (norm_nonneg e)
    (differentiate_bound dom m e)).choose_spec.2 v

theorem partialD_norm (m : ℕ) (e : Plane) : ‖partialD dom m e‖ ≤ ‖e‖ :=
  (extension_to dom (m+1) m (differentiate e) (norm_nonneg e)
    (differentiate_bound dom m e)).choose_spec.1

theorem partialD_scalar (m : ℕ) (e : Plane) (v : State dom (m+1)) :
    scalar dom m (partialD dom m e v) =
      directional dom (m+1) (Nat.succ_le_succ (Nat.zero_le m)) (fun _ => e) v := by
  refine (dense dom (m+1)).induction_on v ?_ ?_
  · exact isClosed_eq ((scalar dom m).continuous.comp (partialD dom m e).continuous)
      (directional dom (m+1) _ _).continuous
  · intro w
    rw [partialD_smooth]
    apply Lp.ext
    filter_upwards [scalar_ae dom m (differentiate e w),
      directional_smooth dom (m+1) (Nat.succ_le_succ (Nat.zero_le m)) (fun _ => e) w]
      with x hx hw
    rw [hx,hw,iteratedFDeriv_one_apply]
    rfl

theorem partialD_ae (m : ℕ) (e : Plane) (v : State dom (m+1)) :
    ∀ᵐ x ∂μΩ, scalar dom m (partialD dom m e v) x =
      v.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ x (fun _ => e) := by
  rw [partialD_scalar]
  exact directional_ae dom (m+1) _ _ _

end Planar.Linearised.Wall.Sobolev
