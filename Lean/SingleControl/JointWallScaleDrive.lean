module
public import SingleControl.JointWallMotion

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Compact families of rescaled body forces -/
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


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


theorem slow_mem (hν : 0 < ν) (hf : MemLp F 2 (time T)) :
    MemLp (fun s => F (s/ν)) 2 (time (ν*T)) := by
  unfold time at *
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hf ⊢
  have h : MemLp F 2 (volume.restrict (Ioo 0 (ν⁻¹*(ν*T)))) := by
    rwa [inv_mul_cancel_left₀ hν.ne']
  simpa only [div_eq_inv_mul] using time_L2 (inv_pos.mpr hν) h

theorem slow_cost (hν : 0 < ν) (hT : 0 < T) (F : ℝ → H Ω) :
    cost (fun t => F (t/ν)) 0 (ν*T) = ν * cost F 0 T := by
  unfold Reset.cost
  rw [← time_integral hν hT.le (fun t => ‖F (t/ν)‖^2)]
  simp only [mul_div_cancel_left₀ _ hν.ne']

theorem slow_drive (Ω : Set Plane) (hν : 0 < ν) (hT : 0 < T) :
    ∃ R : C(Drive Ω T,Drive Ω (ν*T)), ∀ f, ⇑(R f) =ᵐ[time (ν*T)] fun t => f (t/ν) := by
  let R := fun f : Drive Ω T => (slow_mem hν (Lp.memLp f)).toLp _
  have he (f : Drive Ω T) : ⇑(R f) =ᵐ[time (ν*T)] fun t => f (t/ν) :=
    MemLp.coeFn_toLp _
  refine ⟨⟨R,?_⟩,he⟩
  apply LipschitzWith.continuous (K := ⟨Real.sqrt ν,Real.sqrt_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm,dist_eq_norm]
  change ‖R f-R g‖ ≤ Real.sqrt ν * ‖f-g‖
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt hν.le,← force_difference,← force_difference,← slow_cost hν hT]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (he f),
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (he g)] with t hf hg
  rw [Pi.sub_apply,hf,hg,Pi.sub_apply]

theorem reduced_drive (Ω : Set Plane) (hν : 0 < ν) (hT : 0 < T) :
    ∃ R : C(Drive Ω T,Drive Ω (ν*T)), ∀ (f : Drive Ω T) (F : ℝ → H Ω),
      ⇑f =ᵐ[time T] F → ⇑(R f) =ᵐ[time (ν*T)] reduced ν F := by
  obtain ⟨R,hR⟩ := slow_drive Ω hν hT
  refine ⟨(ν^2)⁻¹ • R,?_⟩
  intro f F hf
  have hs : Measure.QuasiMeasurePreserving (fun t : ℝ => t/ν) (time (ν*T)) (time T) := by
    simp only [div_eq_inv_mul]
    apply (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hν.ne')).restrict
    intro t ht
    exact ⟨mul_nonneg (inv_nonneg.mpr hν.le) ht.1,
      (mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hν.le)).trans
        (inv_mul_cancel_left₀ hν.ne' T).le⟩
  change ⇑((ν^2)⁻¹ • R f) =ᵐ[time (ν*T)] _
  filter_upwards [Lp.coeFn_smul (ν^2)⁻¹ (R f),hR f,hs.ae hf] with t ht ht' ht''
  rw [ht,Pi.smul_apply,ht',ht'',reduced]

end SingleControl.JointWall
