module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionLocal
public import ControlFoundations.DistributionMoments

/-!
# The local affine coefficients are fixed along an adjoint evolution

Express the scalar distribution on compact tests by the ordinary integral
of the local affine function. The three test derivatives determine all its
coefficients. Inverting the coordinate rotation also fixes the covector
used in the vector-test formulation.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionMoments
open Set MeasureTheory FlowAnalysis DistributionAffine2D DistributionAffine
open KillingRigidity (localTests)

variable {s : Set (ℝ × ℝ)}

theorem components (l : (ℝ × ℝ) →ₗ[ℝ] ℝ) (p : ℝ × ℝ) :
    l p = l (1,0) * p.1 + l (0,1) * p.2 := by
  have he : p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ) = p := by
    ext <;> simp
  calc
    l p = l (p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ)) := congrArg l he.symm
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm p.1,mul_comm p.2]

theorem slope_injective : Function.Injective slope := by
  intro l m he
  apply LinearMap.ext
  intro p
  have hg := LinearMap.congr_fun he (p.2,-p.1)
  simpa only [slope_apply,GlobalVectorCalculus.quarterTurn,neg_neg,Prod.mk.eta,neg_inj] using hg

theorem constant_basis (hs : IsOpen s) (hne : s.Nonempty)
    (T : ℝ → localTests s → ℝ) (c : ℝ → ℝ) (l : ℝ → (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (haff : ∀ t ∈ Icc (0:ℝ) 1, ∀ φ, T t φ =
      (c t • integralFunctional s + slope (l t) (1,0) • xFunctional s +
        slope (l t) (0,1) • yFunctional s) φ)
    (hd : ∀ φ, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun r => T r φ) 0 (Icc 0 1) t)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : c t = c 0 ∧ l t = l 0 := by
  obtain ⟨hc,hx,hy⟩ := constant_of_zero_derivative hs hne T c
    (fun r => slope (l r) (1,0)) (fun r => slope (l r) (0,1)) haff hd t ht
  refine ⟨hc,slope_injective (LinearMap.ext fun p => ?_)⟩
  rw [components (slope (l t)) p,components (slope (l 0)) p,hx,hy]

/-- The affine intercept and the unrotated test covector are invariant
under a unit step with either sign of the generator. -/
theorem constant_affine (hs : IsOpen s) (hne : s.Nonempty)
    (T : ℝ → localTests s → ℝ) (c : ℝ → ℝ) (l : ℝ → (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (haff : ∀ t ∈ Icc (0:ℝ) 1, ∀ φ, T t φ = ∫ p,
      (c t + slope (l t) p) * (φ : SchwartzMap (ℝ × ℝ) ℝ) p)
    (hd : ∀ φ, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun r => T r φ) 0 (Icc 0 1) t)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : c t = c 0 ∧ l t = l 0 := by
  apply constant_basis hs hne T c l _ hd t ht
  intro r hr φ
  rw [haff r hr,affine_functional_apply]
  apply integral_congr_ae
  filter_upwards with p
  rw [components (slope (l r)) p,add_assoc]

end ControlFoundations.DistributionMoments
