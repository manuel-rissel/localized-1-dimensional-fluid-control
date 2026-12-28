module
public import SingleControl.ResetEvolutionContinuity
public import SingleControl.TorusEvolutionContinuous
public import Planar.FreeControl.Bounded
import Mathlib.Tactic.Positivity

/-! # Uniform kinetic stability and integrated strong stability on a fixed interval -/

@[expose] public noncomputable section
namespace SingleControl.FreeEvolution
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
open Planar.FreeControl
open SingleControl.Reset (Drive)
variable {Ω Γ : Set Plane} {ν T R d s t b l L K : ℝ}
  {x y : H Ω} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- A constant depending on a reference solution alone, simultaneous
in time and in the second trajectory. -/
theorem forced_bound (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (q : EnergyVelocity Ω ν T y G) (hg : MemLp G 2 τ) :
    ∃ C ≥ 0, ∀ {x : H Ω} {F : ℝ → H Ω}, MemLp F 2 τ → ∀ p : EnergyVelocity Ω ν T x F,
      (∀ t ∈ Icc 0 T, ‖p.U t - q.U t‖^2 ≤ C * Reset.penalty x y F G T) ∧
      (∫ t in Icc 0 T, ‖p.w t - q.w t‖^2) ≤ C * Reset.penalty x y F G T := by
  obtain ⟨K,⟨k⟩⟩ := dom.velocity_interpolation
  let A (t : ℝ) := 1 + (4*K^2/ν)*‖q.w t‖^2
  let B := Real.exp (∫ r in (0:ℝ)..T, A r)
  let M := ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hM : 0 ≤ M := sq_nonneg _
  refine ⟨B + M * (B/ν),by positivity,?_⟩
  intro x F hf p
  have he : 0 ≤ Reset.penalty x y F G T := add_nonneg (sq_nonneg _) (Reset.cost_nonneg _ _ _)
  have hi : IntegrableOn A (Icc 0 T) :=
    (integrable_const 1).add ((q.energy.integrable_norm_pow (by norm_num)).const_mul _)
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖(p.U - q.U) t‖^2 + ν * (∫ r in (0:ℝ)..t, ‖curl Ω (p.w r - q.w r)‖^2) ≤
        B * Reset.penalty x y F G T := by
    have hA : Real.exp (∫ r in (0:ℝ)..t, A r) ≤ B := by
      rw [Real.exp_le_exp,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le hT]
      exact integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2))
        (Eventually.of_forall (fun _ => by unfold A; positivity)) (hi.mono_set Ioc_subset_Icc_self)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hA he)
    rw [Reset.penalty,Reset.cost_eq hT]
    exact p.forced_stability q dom k hν hf hg t ht
  constructor
  · intro t ht
    have hpos : 0 ≤ ∫ r in (0:ℝ)..t, ‖curl Ω (p.w r - q.w r)‖^2 :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
    exact (le_add_of_nonneg_right (mul_nonneg hν.le hpos)).trans
      ((hb t ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he))
  have hd := p.dissipation_on q hT hν (Subset.refl _) (hb T ⟨hT,le_rfl⟩)
  refine (Free.integrated_reconstruction dom.curl_bijective (p.energy.sub q.energy)).trans
    ((mul_le_mul_of_nonneg_left hd hM).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) he

end SingleControl.FreeEvolution
