module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Bounds
public import Planar.SmoothReturn.Restriction
public import Planar.InteriorProof.PropSeed

/-! # Compact radial weights and derivatives with zero integral -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

def J : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem J_eq (x : Plane) : J x = (-x.2,x.1) := rfl

structure Weight (ρ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  compact : HasCompactSupport ρ
  radial : ∀ x, fderiv ℝ ρ x (J x) = 0
  mass : (∫ z, ρ z) = 1

theorem weight_exists (hr : 0 < r) :
    ∃ ρ : Plane → ℝ, Weight ρ ∧ tsupport ρ ⊆ Metric.closedBall 0 r := by
  let f := seedCoefficient r ∘ Profile.sq
  have hf : ContDiff ℝ ∞ f := (seedCoefficient_contDiff r).comp Seed.sq_smooth
  have hi : tsupport f ⊆ Metric.closedBall 0 r := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    have hh : Profile.sq x < r^2 := lt_of_not_ge (fun h => hx (seedCoefficient_zero h))
    unfold Profile.sq at hh
    exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.2]) hr.le,
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1]) hr.le⟩
  have hc : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport f) hi
  let b := ∫ z, f z
  have hb : 0 < b := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := (0:Plane)) hf.continuous
      (hf.continuous.integrable_of_hasCompactSupport hc)
    · exact fun _ => seedCoefficient_nonneg _ _
    · exact (seedCoefficient_pos (by simp [Profile.sq,sq_pos_of_pos hr] :
        Profile.sq (0:Plane) < r^2)).ne'
  have hs : tsupport (fun x => b⁻¹ * f x) ⊆ tsupport f :=
    closure_mono fun x hx he => hx (by simp [he])
  refine ⟨fun x => b⁻¹ * f x,⟨contDiff_const.mul hf,
    hc.of_isClosed_subset (isClosed_tsupport _) hs,?_,?_⟩,hs.trans hi⟩
  · intro x
    have hd : fderiv ℝ f x (J x) = 0 := by
      change Moments.part _ _ _ = _
      rw [Seed.radial_part ((seedCoefficient_contDiff r).differentiable (by simp)),J_eq]
      dsimp
      ring
    rw [(((hf.differentiable (by simp) x).hasFDerivAt).const_mul b⁻¹).fderiv]
    simp [hd]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hb.ne'

theorem partial_zero (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (a : Plane) :
    Integrable (fun z => fderiv ℝ u z a) ∧ (∫ z, fderiv ℝ u z a) = 0 := by
  have hd : Integrable (fun z => fderiv ℝ u z a) :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (K := tsupport u) hc fun z hz =>
        tsupport_fderiv_subset ℝ (subset_tsupport _ (show fderiv ℝ u z ≠ 0 from
          fun he => hz (by simp [he]))))
  refine ⟨hd,?_⟩
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := fun _ => (1:ℝ)) (g := u) (v := a) (by simp)
    (by simpa using hd) (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => hu.differentiable (by simp) z)
  simpa using he

end Planar.Interior.SmoothReturn
