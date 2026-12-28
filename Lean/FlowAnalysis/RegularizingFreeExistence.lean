module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RegularizingFreeSmoothLimit
public import FlowAnalysis.SmoothFreeRegularization
public import FlowAnalysis.FourierCutoffExhaustion
public import FlowAnalysis.PhysicalEndpointExtension

@[expose] public section

/-!
# Actual regularizing free evolution for every physical L2 datum

Canonical real solenoidal Fourier approximations converge to the given L2
datum and contract its initial energy. The already proved smooth free flow
and its positive-delay estimates therefore instantiate the general rough
limit construction. No additional existence, uniqueness, regularity, or
compactness premise is introduced.
-/

noncomputable section

namespace FlowAnalysis.RegularizingFreeExistence

open Set Filter TorusFourier TorusSobolev TorusReal RealSmoothSobolev
open RoughPhysicalTrajectories RealSobolevDensity PhysicalEndpointExtension
open SobolevFourierTail WeakSolenoidalCharacterization
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

/-- A genuine smooth free evolution is already a regularizing curve for
its own smooth initial datum. -/
def ofSmooth {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : (ℝ × ℝ) → (ℝ × ℝ)) p = 0) :
    RegularizingFreeCurve ν (realize 0 v) where
  state t := realize 0 (D.curve v t)
  continuous := SmoothFreeEvolution.continuousOn_nonnegative D 0 v hv
  initial := by rw [D.initial]
  smoothState := D.curve v
  smooth_matches _ _ := rfl
  divergence t _ := D.divergence v hv t
  equation m t ht := by
    rw [SmoothFreeRegularization.rhs_zero]
    exact D.hasDerivAt v hv m t ht.le

def approximation (x : Phase ((0 : ℕ) : ℝ)) (N : ℕ) : SmoothField :=
  smoothApproximation (box N) x.val.val

theorem approximation_divergence (x : Phase ((0 : ℕ) : ℝ)) (N : ℕ) :
    ∀ p, PhysicalStress.divergence (approximation x N : (ℝ × ℝ) → (ℝ × ℝ)) p = 0 :=
  smoothApproximation_divergence (box N) x.val.val x.property.1
    ((isWeaklySolenoidal_iff_leray_eq_self x.val.val).mp x.property.2)

theorem approximation_norm_le (x : Phase ((0 : ℕ) : ℝ)) (N : ℕ) :
    ‖realize 0 (approximation x N)‖ ≤ ‖x.val‖ := by
  rw [approximation, realize_smoothApproximation 0 _ _ x.property.1]
  exact SobolevFourierTail.truncate_norm_le ((0 : ℕ) : ℝ) _ x.val

theorem approximation_tendsto (x : Phase ((0 : ℕ) : ℝ)) :
    Tendsto (fun N => realize 0 (approximation x N)) atTop (𝓝 x.val) :=
  smoothApproximation_box_tendsto 0 x.val x.property.1

def approximationCurve {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (x : Phase ((0 : ℕ) : ℝ)) (N : ℕ) : RegularizingFreeCurve ν (realize 0 (approximation x N)) :=
  ofSmooth D (approximation x N) (approximation_divergence x N)

theorem approximation_delayed_bounded {ν : ℝ} (hν : 0 < ν)
    (D : SmoothFreeEvolution.Data ν) (x : Phase ((0 : ℕ) : ℝ)) :
    RegularizingFreeSmoothLimit.DelayedBounded (fun N => realize 0 (approximation x N))
      (approximationCurve D x) := by
  intro a b ha hab m
  obtain ⟨K, hK, hKb⟩ := SmoothFreeRegularization.delayed_bound hν D m ha hab (sq_nonneg ‖x.val‖)
  refine ⟨Real.sqrt K, Real.sqrt_nonneg K, fun N t ht => ?_⟩
  have hk := hKb (approximation x N) (approximation_divergence x N)
    (pow_le_pow_left₀ (norm_nonneg _) (approximation_norm_le x N) 2) t ht
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg K)).mp
  change ‖realize m (D.curve (approximation x N) t)‖ ^ 2 ≤ (Real.sqrt K) ^ 2
  simpa only [Real.sq_sqrt hK] using hk

/-- The actual rough-data free curve is constructed, rather than supplied
as an additional standard-evolution assumption. -/
def curve {ν : ℝ} (hν : 0 < ν) (D : SmoothFreeEvolution.Data ν)
    (x : Phase ((0 : ℕ) : ℝ)) : RegularizingFreeCurve ν x.val :=
  RegularizingFreeSmoothLimit.curve (fun N => realize 0 (approximation x N))
    (approximationCurve D x) hν (approximation_tendsto x) (approximation_delayed_bounded hν D x)

theorem state_approximation_tendstoUniformlyOn {ν : ℝ} (hν : 0 < ν)
    (D : SmoothFreeEvolution.Data ν) (x : Phase ((0 : ℕ) : ℝ)) (T : ℝ) :
    TendstoUniformlyOn (fun N t => realize 0 (D.curve (approximation x N) t))
      (curve hν D x).state atTop (Icc 0 T) :=
  RegularizingFreeL2Limit.tendstoUniformlyOn_state
    (fun N => realize 0 (approximation x N)) (approximationCurve D x) hν (approximation_tendsto x) T

theorem smooth_approximation_tendstoUniformlyOn {ν : ℝ} (hν : 0 < ν)
    (D : SmoothFreeEvolution.Data ν) (x : Phase ((0 : ℕ) : ℝ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℕ) :
    TendstoUniformlyOn (fun N t => realize m (D.curve (approximation x N) t))
      (fun t => realize m ((curve hν D x).smoothState t)) atTop (Icc a b) :=
  RegularizingFreeSmoothLimit.tendstoUniformlyOn_smoothState
    (fun N => realize 0 (approximation x N)) (approximationCurve D x) hν
    (approximation_tendsto x) (approximation_delayed_bounded hν D x) ha hab m

/-- The positive-delay regularity constant precedes the physical L2 datum,
and retains the exact initial energy budget under Fourier approximation. -/
theorem delayed_bound {ν : ℝ} (hν : 0 < ν) (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Phase ((0 : ℕ) : ℝ), ‖x.val‖ ^ 2 ≤ R →
      ∀ t ∈ Icc a b, ‖realize m ((curve hν D x).smoothState t)‖ ^ 2 ≤ K := by
  obtain ⟨K, hK, hKb⟩ := SmoothFreeRegularization.delayed_bound hν D m ha hab hR
  refine ⟨K, hK, fun x hx t ht => ?_⟩
  apply RegularizingFreeSmoothLimit.curve_norm_sq_le
    (fun N => realize 0 (approximation x N)) (approximationCurve D x) hν
    (approximation_tendsto x) (approximation_delayed_bounded hν D x) m (ha.trans_le ht.1)
  intro N
  exact hKb (approximation x N) (approximation_divergence x N)
    ((pow_le_pow_left₀ (norm_nonneg _) (approximation_norm_le x N) 2).trans hx) t ht

theorem state_eq_of_smooth {ν : ℝ} (hν : 0 < ν) (D : SmoothFreeEvolution.Data ν)
    (v : SmoothField) (hv : ∀ p, PhysicalStress.divergence (v : (ℝ × ℝ) → (ℝ × ℝ)) p = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (curve hν D (PhysicalEndpointExtension.ofSmooth 0 v hv)).state t = realize 0 (D.curve v t) :=
  RegularizingFreeUniqueness.state_unique hν
    (curve hν D (PhysicalEndpointExtension.ofSmooth 0 v hv)) (ofSmooth D v hv) ht

theorem smoothState_eq_of_smooth {ν : ℝ} (hν : 0 < ν) (D : SmoothFreeEvolution.Data ν)
    (v : SmoothField) (hv : ∀ p, PhysicalStress.divergence (v : (ℝ × ℝ) → (ℝ × ℝ)) p = 0)
    {t : ℝ} (ht : 0 < t) :
    (curve hν D (PhysicalEndpointExtension.ofSmooth 0 v hv)).smoothState t = D.curve v t :=
  RegularizingFreeUniqueness.smoothState_unique hν
    (curve hν D (PhysicalEndpointExtension.ofSmooth 0 v hv)) (ofSmooth D v hv) ht

end FlowAnalysis.RegularizingFreeExistence
