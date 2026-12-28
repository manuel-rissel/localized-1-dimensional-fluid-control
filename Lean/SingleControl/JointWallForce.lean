module
public import SingleControl.JointWallIdentify

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The continuous force map for a fixed slot -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


theorem restrict_drive (Ω : Set Plane) (ha : 0 ≤ a) (hd : 0 ≤ d) (ht : a+d ≤ T) :
    ∃ R : C(Drive Ω T,Drive Ω d), ∀ f, ⇑(R f) =ᵐ[time d] fun t => f (a+t) := by
  choose R hR using fun f : Drive Ω T => shift_Lp ha ht f
  refine ⟨⟨R,?_⟩,hR⟩
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← force_difference,← force_difference]
  have he : cost (⇑(R f) - ⇑(R g)) 0 d = cost (fun t => (⇑f-⇑g) (a+t)) 0 d := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hR f),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hR g)] with t hf hg
    rw [Pi.sub_apply,hf,hg,Pi.sub_apply]
  rw [he,cost_shift _ a hd,add_zero]
  exact cost_mono (Ioo_subset_Ioo ha ht) ((Lp.memLp f).sub (Lp.memLp g))

theorem joint_drive (ha : 0 ≤ a) (hd : 0 ≤ d) (ht : a+d ≤ T) (f : C(K,Drive Ω T)) :
    ∃ R : C(K,Drive Ω d), ∀ k, ⇑(R k) =ᵐ[time d] fun t => f k (a+t) := by
  obtain ⟨R,hR⟩ := restrict_drive Ω ha hd ht
  exact ⟨R.comp f,fun k => hR (f k)⟩

end SingleControl.JointWall
