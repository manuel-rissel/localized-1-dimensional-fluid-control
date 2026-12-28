module
public import Boundary.TubeTime
public import Boundary.TubeRadius
public import Boundary.WallPath
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The time multiplier of the exponential barrier for an L² drift -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Real
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
  {φ ψ : Plane → ℝ} {x : Plane}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

structure Growth (S M : ℝ) (g a b : ℝ → ℝ) : Prop where
  cont : ContinuousOn a (Icc 0 S)
  lower : ∀ t ∈ Icc 0 S, M ≤ a t
  finite : MemLp b 2 (volume.restrict (Icc (0:ℝ) S))
  rate : ∀ t, b t = a t * g t
  primitive : ∀ t ∈ Icc 0 S, a t - a 0 = ∫ s in (0:ℝ)..t, b s

theorem growth {g : ℝ → ℝ} (hg : MemLp g 2 τ) (hn : ∀ t, 0 ≤ g t) (hS : 0 ≤ S)
    (hM : 0 ≤ M) :
    ∃ a b, Growth S M g a b ∧ a S = M * exp (∫ t in (0:ℝ)..S, g t) := by
  let p (t : ℝ) := ∫ r in (0:ℝ)..t, g r
  let a (t : ℝ) := M * exp (p t)
  let b (t : ℝ) := a t * g t
  have hi : IntervalIntegrable g volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr (hg.integrable (by norm_num))
  have hac : AbsolutelyContinuousOnInterval p 0 S :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have ha : AbsolutelyContinuousOnInterval a 0 S := by
    obtain ⟨C,hC⟩ := hac.exists_bound
    have h : ContDiff ℝ 1 (fun y : ℝ => M * exp y) := by fun_prop
    obtain ⟨K,hK⟩ := h.contDiffOn.exists_lipschitzOnWith (by decide)
      (convex_Icc (-C) C) isCompact_Icc
    exact hK.comp_absolutelyContinuousOnInterval (fun s hs => abs_le.mp (hC s hs)) hac
  have hc : ContinuousOn a (Icc 0 S) := by simpa only [uIcc_of_le hS] using ha.continuousOn
  have hm : MemLp b 2 τ := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine hg.of_le_mul (c := C)
      ((hc.aestronglyMeasurable measurableSet_Icc).mul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _))
  have hd : ∀ᵐ t ∂τ, HasDerivAt a (b t) t := by
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Icc] with t ht h
    have hp : HasDerivAt p (g t) t := ht (by rwa [uIcc_of_le hS]) 0 left_mem_uIcc
    exact (hp.exp.const_mul M).congr_deriv (mul_assoc _ _ _).symm
  refine ⟨a,b,⟨hc,?_,hm,fun _ => rfl,?_⟩,rfl⟩
  · intro t ht
    exact le_mul_of_one_le_right hM
      (one_le_exp_iff.mpr (intervalIntegral.integral_nonneg ht.1 (fun t _ => hn t)))
  · intro t ht
    have hsub : uIcc (0:ℝ) t ⊆ uIcc 0 S := by
      rw [uIcc_of_le ht.1,uIcc_of_le hS]
      exact Icc_subset_Icc_right ht.2
    rw [← (ha.mono hsub).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hd).mono fun t h => h.deriv

def growthRate (κ α : ℝ) (D : ℝ → Scalar Ω →L[ℝ] H Ω) (t : ℝ) :=
  κ * α^2 + α * ‖D t‖

theorem rate_integral (hS : 0 ≤ S) (hd : MemLp D 2 τ) (κ α : ℝ) :
    (∫ t in (0:ℝ)..S, growthRate κ α D t) =
      κ * S * α^2 + α * (∫ t in (0:ℝ)..S, ‖D t‖) := by
  have hi : IntervalIntegrable (fun t => ‖D t‖) volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr (hd.norm.integrable (by norm_num))
  unfold growthRate
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul]
  ring

end SingleControl.AppendixWall
