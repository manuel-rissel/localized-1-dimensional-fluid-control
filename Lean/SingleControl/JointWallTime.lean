module
public import SingleControl.JointWallClock

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pulling the momentum and energy integrals back to physical time -/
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


theorem time_ae (hν : 0 < ν) :
    Measure.QuasiMeasurePreserving (fun s : ℝ => ν*s)
      (volume.restrict (Ioo a T)) (volume.restrict (Ioo (ν*a) (ν*T))) := by
  apply (Measure.quasiMeasurePreserving_smul volume hν.ne').restrict
  exact fun _ ht => ⟨mul_lt_mul_of_pos_left ht.1 hν,mul_lt_mul_of_pos_left ht.2 hν⟩

theorem time_ae_zero (hν : 0 < ν) :
    Measure.QuasiMeasurePreserving (fun s : ℝ => ν*s)
      (volume.restrict (Ioo 0 T)) (volume.restrict (Ioo 0 (ν*T))) := by
  simpa only [mul_zero] using time_ae (T := T) (a := 0) hν

theorem time_integrable (hν : 0 < ν) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo (ν*a) (ν*T))) :
    IntegrableOn (fun s => g (ν*s)) (Ioo a T) := by
  rcases le_total a T with hat|hat
  · have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (mul_le_mul_of_nonneg_left hat hν.le)).mpr hg
    have hi' := hi.comp_mul_left (c := ν)
    rw [mul_div_cancel_left₀ _ hν.ne',mul_div_cancel_left₀ _ hν.ne'] at hi'
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp hi'
  simp [Ioo_eq_empty_of_le hat]

theorem time_memLp {E : Type} [NormedAddCommGroup E] {g : ℝ → E}
    (hν : 0 < ν) (hg : MemLp g 2 (volume.restrict (Ioo (ν*a) (ν*T)))) :
    MemLp (fun s => g (ν*s)) 2 (volume.restrict (Ioo a T)) := by
  have hm := hg.aestronglyMeasurable.comp_quasiMeasurePreserving (time_ae hν)
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    (time_integrable (g := fun t => ‖g t‖ ^ 2) hν (hg.integrable_norm_pow (by norm_num)))

theorem time_L2 {E : Type} [NormedAddCommGroup E] {g : ℝ → E}
    (hν : 0 < ν) (hg : MemLp g 2 (volume.restrict (Ioo 0 (ν*T)))) :
    MemLp (fun s => g (ν*s)) 2 (volume.restrict (Ioo 0 T)) :=
  time_memLp hν (by rwa [mul_zero])

theorem time_integral (hν : 0 < ν) (hT : 0 ≤ T) (g : ℝ → ℝ) :
    ν * (∫ t in Ioo 0 T, g (ν*t)) = ∫ t in Ioo 0 (ν*T), g t := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,Measure.restrict_congr_set Ioo_ae_eq_Icc,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT,← intervalIntegral.integral_of_le
      (mul_nonneg hν.le hT),intervalIntegral.mul_integral_comp_mul_left,mul_zero]

end SingleControl.JointWall
