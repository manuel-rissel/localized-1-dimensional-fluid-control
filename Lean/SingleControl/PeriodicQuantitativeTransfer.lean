module
public import SingleControl.PeriodicQuantitativeSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Transfer from the unit-cell estimates to physical variables -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

open ControlFoundations ControlFoundations.Registry ControlFoundations.EnergyApproximation
open ControlFoundations.SobolevObservations (H forget)
open Planar.Extras.TorusData Planar.PeriodicData TorusEvolution
variable {k : ℕ} {x y : L2} {u v f g : ℝ → L2}

def factor := (period^2)^2

theorem scale_ge : 1 ≤ factor := by
  have hp : 1 ≤ period := by unfold period; linarith [Real.pi_gt_three]
  exact one_le_pow₀ (one_le_pow₀ hp)

theorem scale_pos : 0 < factor := zero_lt_one.trans_le scale_ge

theorem in_range (hν : ν ∈ Icc l L) :
    ν / period ^ 2 ∈ Icc (l / period ^ 2) (L / period ^ 2) :=
  ⟨div_le_div_of_nonneg_right hν.1 (sq_nonneg _),div_le_div_of_nonneg_right hν.2 (sq_nonneg _)⟩

theorem sample_point (j : ℕ) (w : Model ν T) (t : ℝ) :
    point j (velocity w t) = factor * size j (w.state t) := by
  rw [point,velocity,SobolevLimit.hsNorm_physical,mul_pow]
  rfl

theorem sample_gap (j : ℕ) (w : Model ν T) (z : Model μ T) (t : ℝ) :
    point j (velocity w t - velocity z t) = factor * trajectory j w z t := by
  rw [point,velocity,velocity,hs_physical,mul_pow]
  rfl

theorem sample_force (j : ℕ) (w : Model ν T) :
    integralSq (j-1) 0 T (drive w) = factor * forceSq j 0 w := by
  unfold integralSq forceSq
  rw [← integral_const_mul]
  simp only [drive,point,SobolevLimit.hsNorm_physical,mul_pow,factor]

theorem sample_load (j : ℕ) (w : Model ν T) (z : Model μ T) :
    cost (j-1) 0 T (drive w) (drive z) = factor * total j w z := by
  unfold cost integralSq total
  rw [← integral_const_mul]
  simp only [drive,point,hs_physical,mul_pow,factor,loadGap,gap]

theorem sample_error (j k : ℕ) (w : Model ν T) (z : Model μ T) :
    let D := error j k T ν μ (velocity w 0) (velocity z 0) (drive w) (drive z)
    trajectory k w z 0 ≤ D ∧ total j w z ≤ D ∧ (ν/period^2 - μ/period^2)^2 ≤ D := by
  dsimp only [error]
  rw [sample_gap,sample_load,← sub_div,div_pow]
  have he : 0 ≤ trajectory k w z 0 := sq_nonneg _
  have hf := total_nn j w z
  have hp := scale_ge
  have h₀ : (ν-μ)^2 / factor ≤ (ν-μ)^2 := div_le_self (sq_nonneg _) hp
  exact ⟨(le_mul_of_one_le_left he hp).trans (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (mul_nonneg scale_pos.le hf)) (sq_nonneg _)),
    (le_mul_of_one_le_left hf hp).trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (mul_nonneg scale_pos.le he)) (sq_nonneg _)),
    h₀.trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg scale_pos.le he) (mul_nonneg scale_pos.le hf)))⟩

theorem Sample.bounded {w : ℕ → Model ν T} (h : Sample j k b x f u w)
    {M : ℝ} (hx : point k x ≤ M) (hf : integralSq (j-1) 0 T f ≤ M) :
    ∀ᶠ n in atTop, admissible j k (M+1) (w n) := by
  filter_upwards [h.xsq.eventually (gt_mem_nhds (hx.trans_lt (lt_add_one M))),
    h.fsq.eventually (gt_mem_nhds (hf.trans_lt (lt_add_one M)))] with n hn hm
  rw [sample_point] at hn
  rw [sample_force] at hm
  exact ⟨(le_mul_of_one_le_left (sq_nonneg _) scale_ge).trans hn.le,
    (le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) scale_ge).trans hm.le⟩

theorem sample_bound (w : Model ν T) (h : pathSq j b B w) {t : ℝ} (ht : t ∈ Icc b T) :
    point j (velocity w t) + integralSq (j+1) b T (velocity w) ≤ 2 * factor * B := by
  rw [sample_point,integralSq]
  simp only [sample_point,integral_const_mul]
  rw [← mul_add,mul_assoc,two_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.1 t ht) h.2) scale_pos.le

theorem sample_comparison {C M : ℝ} (hc : within j k b (l / period^2) (L / period^2) M C T)
    (hν : ν ∈ Icc l L) (hμ : μ ∈ Icc l L)
    (w : Model ν T) (z : Model μ T)
    (hw : admissible j k M w) (hz : admissible j k M z)
    {t : ℝ} (ht : t ∈ Icc b T) :
    point j (velocity w t - velocity z t) + cost (j+1) b T (velocity w) (velocity z) ≤
      2 * factor * C * error j k T ν μ (velocity w 0) (velocity z 0) (drive w) (drive z) := by
  obtain ⟨h₁,h₂,h₃⟩ := sample_error j k w z
  have h := hc (in_range hν) (in_range hμ) w z hw hz _ h₁ h₂ h₃
  rw [sample_gap,cost,integralSq]
  simp only [sample_gap,integral_const_mul]
  rw [← mul_add,mul_assoc (2 * factor),mul_assoc,two_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.1 t ht) h.2) scale_pos.le

end SingleControl.PeriodicQuantitative
