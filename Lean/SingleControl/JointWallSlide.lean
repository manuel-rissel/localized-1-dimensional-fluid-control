module
public import SingleControl.JointWallDrift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform short free intervals beginning at an arbitrary time -/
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


variable {J : Set ℝ} {L : Type} [TopologicalSpace L] {B : L → ℝ → ℝ}


theorem slide_map (Ω : Set Plane) (T : ℝ) :
    ∃ S : C(Drive Ω T × ℝ,Drive Ω T), ∀ f t,
      ⇑(S (f,t)) =ᵐ[time T] Cut.slide f t := by
  let R (w : Cut.GlobalForce Ω) : Drive Ω T :=
    ((Lp.memLp w).mono_measure Measure.restrict_le_self).toLp _
  have he (w : Cut.GlobalForce Ω) : ⇑(R w) =ᵐ[time T] ⇑w :=
    MemLp.coeFn_toLp _
  have hc : Continuous R := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← force_difference,Lp.norm_sq_eq_integral_norm_sq]
    have hh : cost (⇑(R u)-⇑(R v)) 0 T =
        ∫ t in Ioo 0 T, ‖(u-v : Cut.GlobalForce Ω) t‖^2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (he u),
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (he v),
        ae_restrict_of_ae (Lp.coeFn_sub u v)] with t hu hv h
      rw [Pi.sub_apply,hu,hv,h,Pi.sub_apply]
    rw [hh]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _)
      ((Lp.memLp _).integrable_norm_pow (by norm_num))
  exact ⟨⟨fun i => R (Cut.shiftAll i.1 i.2),hc.comp Cut.shift_continuous⟩,
    fun f t => (he _).trans (ae_restrict_of_ae (Cut.shift_ae f t))⟩

theorem gap_force (h : Gap 1 d F x q) (hf : F =ᵐ[time d] U) : Gap 1 d U x q := by
  obtain ⟨u,v,hv,hq⟩ := h
  obtain ⟨w,hw⟩ := energy_force u hf
  exact ⟨w,v,by rw [hw]; exact hv,hq⟩

end SingleControl.JointWall
