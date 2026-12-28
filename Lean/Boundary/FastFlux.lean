module
public import Boundary.DriftPullback
public import Boundary.Balance
public import Boundary.WallPath

/-!
# The weak flux identity in compressed time

The affine time change scales the flux by its slope. Equality of fluxes
almost everywhere on the interval suffices for equality of every tested
increment, including the one at the terminal time.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory
open scoped InnerProductSpace

variable {Ω : Set Plane} {b S δ : ℝ} {z : ℝ → Scalar Ω} {A B : ℝ → H Ω}

/-- The scalar increment identity with an arbitrary initial time. -/
def IntervalFlux (a b : ℝ) (z : ℝ → Scalar Ω) (A : ℝ → H Ω) : Prop :=
  ∀ q : TestSpace Ω, ∀ t ∈ Icc a b, ⟪q.val,z t - z a⟫_ℝ =
    ⟪testGrad Ω q, ∫ s in a..t, A s⟫_ℝ

theorem IntervalFlux.fast (h : IntervalFlux (b-δ*S) b z A) (hδ : 0 < δ) :
    WeakFlux S (fun s => z (fastTime b S δ s)) (fun s => δ • A (fastTime b S δ s)) := by
  intro q t ht
  have hm : fastTime b S δ t ∈ Icc (b-δ*S) b := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg hδ.le ht.1), ?_⟩
    unfold fastTime
    linarith only [mul_le_mul_of_nonneg_left ht.2 hδ.le]
  have hi : (∫ s in (0 : ℝ)..t, δ • A (fastTime b S δ s)) =
      ∫ s in b-δ*S..fastTime b S δ t, A s := by
    unfold fastTime
    rw [intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_mul_left (f := fun x => A (b-δ*S+x)),
      intervalIntegral.integral_comp_add_left, mul_zero, add_zero]
  simpa only [hi, show fastTime b S δ 0 = b-δ*S by simp [fastTime]] using h q _ hm

theorem WeakFlux.congr_flux (h : WeakFlux S z A)
    (he : A =ᵐ[volume.restrict (Icc 0 S)] B) : WeakFlux S z B := by
  intro q t ht
  have hi : (∫ s in (0 : ℝ)..t, A s) = ∫ s in (0 : ℝ)..t, B s := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) he
  rw [h q t ht, hi]

theorem WeakFlux.smul (h : WeakFlux S z A) (r : ℝ) : WeakFlux S (r • z) (r • A) := by
  intro q t ht
  simp only [Pi.smul_apply, ← smul_sub, intervalIntegral.integral_smul,
    real_inner_smul_right, h q t ht]

end LocalizedBoundary
