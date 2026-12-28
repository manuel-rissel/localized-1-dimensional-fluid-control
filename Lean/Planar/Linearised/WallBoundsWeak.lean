module

public import Planar.Linearised.WallBoundsSpace
public import Boundary.ClassicalPoisson

/-! # Identification of the completed jets with weak derivatives

Interior integration by parts passes to the Sobolev closure. The
fundamental lemma of the calculus of variations then identifies each
higher component uniquely from the scalar L² representative.
-/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ) (m : ℕ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 550000

/-- Evaluation of a derivative tensor against any list of directions. -/
def directional {j : ℕ} (hj : j ≤ m) (d : Fin j → Plane) : State dom m →L[ℝ] Scalar Ω :=
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Plane) ℝ d
  (L.compLpL 2 μΩ).comp ((PiLp.proj 2 (fun i : Fin (m+1) =>
    Lp (Plane [×(i:ℕ)]→L[ℝ] ℝ) 2 μΩ) ⟨j,Nat.lt_succ_of_le hj⟩).comp (space dom m).subtypeL)

theorem directional_ae {j : ℕ} (hj : j ≤ m) (d : Fin j → Plane) (u : State dom m) :
    ∀ᵐ x ∂μΩ, directional dom m hj d u x = u.val ⟨j,Nat.lt_succ_of_le hj⟩ x d :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Plane) ℝ d).coeFn_compLpL _

theorem directional_smooth {j : ℕ} (hj : j ≤ m) (d : Fin j → Plane) (v : Smooth) :
    ∀ᵐ x ∂μΩ, directional dom m hj d (ofSmooth dom m v) x =
      iteratedFDeriv ℝ j v.val x d := by
  filter_upwards [directional_ae dom m hj d (ofSmooth dom m v), order_ae dom j v] with x hx he
  exact hx.trans (congrArg (fun M : Plane [×j]→L[ℝ] ℝ => M d) he)

include dom in
private theorem pairing_continuous {q : Plane → ℝ} (hq : Continuous q) :
    Continuous (fun u : Scalar Ω => ∫ x in Ω, q x * u x) := by
  apply (innerSL ℝ (WallData.read dom hq)).continuous.congr
  intro u
  rw [innerSL_apply_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [WallData.read_ae dom hq] with x hx
  rw [Real.inner_apply,hx]

/-- Weak derivative identity in every direction, through order m. -/
theorem weak_derivative {j : ℕ} (hj : j + 1 ≤ m) (d : Fin (j+1) → Plane)
    (u : State dom m) (q : Plane → ℝ) (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q)
    (hs : tsupport q ⊆ Ω) :
    (∫ x in Ω, q x * directional dom m hj d u x) =
      -(∫ x in Ω, fderiv ℝ q x (d 0) *
        directional dom m (Nat.le_of_succ_le hj) (Fin.tail d) u x) := by
  have hc : Continuous (fun x => fderiv ℝ q x (d 0)) :=
    (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  refine congrFun ((dense dom m).equalizer
    ((pairing_continuous dom hq.continuous).comp (directional dom m hj d).continuous)
    ((pairing_continuous dom hc).comp (directional dom m
      (Nat.le_of_succ_le hj) (Fin.tail d)).continuous).neg ?_) u
  funext v
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Plane) ℝ (Fin.tail d)
  let f := L ∘ iteratedFDeriv ℝ j v.val
  have hm : ContDiff ℝ ∞ (iteratedFDeriv ℝ j v.val) :=
    (smooth v).iteratedFDeriv_right (by simp)
  have hf : ContDiff ℝ ∞ f := L.contDiff.comp hm
  have he (x : Plane) : iteratedFDeriv ℝ (j+1) v.val x d = fderiv ℝ f x (d 0) := by
    have h := L.hasFDerivAt.comp x (hm.differentiable (by simp) x).hasFDerivAt
    unfold f
    rw [h.fderiv,iteratedFDeriv_succ_apply_left]
    rfl
  refine (integral_congr_ae ?_).trans ((interior_ibp hq hk hs hf (d 0)).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [directional_smooth dom m hj d v] with x hx
    exact congrArg (q x * ·) (hx.trans (he x))
  · filter_upwards [directional_smooth dom m (Nat.le_of_succ_le hj) (Fin.tail d) v] with x hx
    exact congrArg (fderiv ℝ q x (d 0) * ·) hx.symm

theorem directional_zero (u : State dom m) (d : Fin 0 → Plane) :
    directional dom m (Nat.zero_le m) d u = scalar dom m u := by
  refine congrFun ((dense dom m).equalizer
    (directional dom m (Nat.zero_le m) d).continuous (scalar dom m).continuous ?_) u
  funext v
  apply Lp.ext
  filter_upwards [directional_smooth dom m (Nat.zero_le m) d v,scalar_ae dom m v]
    with x hx hv using hx.trans ((iteratedFDeriv_zero_apply d).trans hv.symm)

private theorem vanishing (u : State dom m) (hu : scalar dom m u = 0) (j : ℕ)
    (hj : j ≤ m) (d : Fin j → Plane) : directional dom m hj d u = 0 := by
  induction j with
  | zero => exact (directional_zero dom m u d).trans hu
  | succ j ih =>
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 μΩ).symm
    apply scalar_eq_of_interior_tests dom.isOpen dom.bounded (continuous_const (y := (0:ℝ)))
    intro q hq hk hs
    rw [weak_derivative dom m hj d u q hq hk hs,ih]
    have hzero : (∫ x in Ω, fderiv ℝ q x (d 0) * (0 : Scalar Ω) x) = 0 := by
      refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [Lp.coeFn_zero ℝ 2 μΩ] with x hx
      exact (congrArg (fderiv ℝ q x (d 0) * ·) hx).trans (mul_zero _)
    rw [hzero]
    simp

/-- The completed space has no independent higher components invisible
in L². A countable dense set of direction lists suffices for a single
full-measure set for each tensor. -/
theorem scalar_injective : Function.Injective (scalar dom m) := by
  intro u v he
  let w := u - v
  have hw : scalar dom m w = 0 := by simp only [w,map_sub,he,sub_self]
  apply sub_eq_zero.mp
  apply Subtype.ext
  ext1 i
  let D := Fin (i:ℕ) → Plane
  let d := TopologicalSpace.denseSeq D
  have h (n : ℕ) : ∀ᵐ x ∂μΩ, w.val i x (d n) = 0 := by
    have hh := directional_ae dom m (Nat.le_of_lt_succ i.isLt) (d n) w
    rw [vanishing dom m w hw] at hh
    filter_upwards [hh,Lp.coeFn_zero ℝ 2 μΩ] with x hx hz using hx.symm.trans hz
  change w.val i = 0
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr h,Lp.coeFn_zero (Plane [×(i:ℕ)]→L[ℝ] ℝ) 2 μΩ] with x hx hz
  refine Eq.trans ?_ hz.symm
  apply DFunLike.coe_injective
  exact (TopologicalSpace.denseRange_denseSeq D).equalizer
    (w.val i x).cont (continuous_const (y := (0:ℝ))) (funext hx)

end Planar.Linearised.Wall.Sobolev
