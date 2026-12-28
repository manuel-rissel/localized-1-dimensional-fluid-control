module
public import SingleControl.TorusEvolutionFields
public import ControlFoundations.ForceProjection
import Mathlib.Tactic.Ring

/-! # Changing viscosity in the physical momentum and energy identities -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

theorem scaled_time (hν : 0 < ν) (hR : ν*T ≤ R) :
    MapsTo (fun t => ν*t) (Icc 0 T) (Icc 0 R) :=
  fun _ ht => ⟨mul_nonneg hν.le ht.1,(mul_le_mul_of_nonneg_left ht.2 hν.le).trans hR⟩

theorem scaled_integrable (hν : 0 < ν) (hT : 0 ≤ T) (hR : ν*T ≤ R)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 R)) :
    IntegrableOn (fun t => g (ν*t)) (Icc 0 T) := by
  have hi : IntervalIntegrable g volume 0 (ν*T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (mul_nonneg hν.le hT)).mpr
      (hg.mono_set (Icc_subset_Icc_right hR))
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
  simpa only [zero_div,mul_div_cancel_left₀ T hν.ne'] using hi.comp_mul_left (c := ν)

theorem scaled_energy (hν : 0 < ν) (hT : 0 ≤ T) (hR : ν*T ≤ R)
    {u : ℝ → L2} (hu : MemL2Hs j R u) : MemL2Hs j T (fun t => ν • u (ν*t)) := by
  have hc := (Measure.quasiMeasurePreserving_smul volume hν.ne').restrict (scaled_time hν hR)
  have he := hc.ae hu.2.1
  refine ⟨(hu.1.comp_quasiMeasurePreserving hc).const_smul ν,he.mono fun t ht =>
    (hs_mul ν ht).1,?_⟩
  apply Integrable.congr ((scaled_integrable hν hT hR hu.2.2).const_mul (|ν|^2))
  filter_upwards [he] with t ht
  change MemHs j (u (ν*t)) at ht
  rw [(hs_mul ν ht).2,mul_pow]

theorem scaled_momentum (hν : 0 < ν) (hT : 0 ≤ T) (hR : ν*T ≤ R)
    {u f : ℝ → L2} (hu : Momentum 1 R u f) :
    Momentum ν T (fun t => ν • u (ν*t)) (fun t => ν^2 • f (ν*t)) := by
  intro φ hφ hd
  obtain ⟨hi,he⟩ := hu φ hφ hd
  simp_rw [tested_mul,Momentum.pairing_smul_left]
  refine ⟨(scaled_integrable hν hT hR hi).const_mul _,?_⟩
  intro t ht
  rw [he _ (scaled_time hν hR ht),mul_add,intervalIntegral.integral_const_mul,
    sq,mul_assoc ν ν,intervalIntegral.mul_integral_comp_mul_left (f := fun s => testedRHS 1 (u s) (f s) φ) ν,mul_zero]

theorem scaled_balance (ν : ℝ) {x : L2} {u f : ℝ → L2} (h : Solution 1 R x f u)
    {t : ℝ} (ht : ν*t ∈ Icc 0 R) :
    ‖ν • u (ν*t)‖ ^ 2 + 2 * ν * (∫ s in (0:ℝ)..t, dissipation (ν • u (ν*s))) =
    ‖ν • x‖ ^ 2 + 2 * (∫ s in (0:ℝ)..t, pairing (ν^2 • f (ν*s)) (ν • u (ν*s))) := by
  have he := congrArg (ν^2 * ·) (h.balance (ν*t) ht)
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,dissipation_mul,power_mul,
    intervalIntegral.integral_const_mul]
  rw [← mul_zero ν,← intervalIntegral.mul_integral_comp_mul_left,
    ← intervalIntegral.mul_integral_comp_mul_left] at he
  linear_combination he

theorem scaled_solution (hν : 0 < ν) (hT : 0 ≤ T) (hR : ν*T ≤ R)
    {x : L2} {u f g : ℝ → L2} (h : Solution 1 R x f u)
    (hg : (fun t => ν^2 • f (ν*t)) =ᵐ[volume.restrict (Icc 0 T)] g) :
    Solution ν T (ν • x) g (fun t => ν • u (ν*t)) := by
  apply ForceProjection.solution_congr (hg.mono fun t ht => congrArg _ ht)
  refine ⟨by rw [mul_zero,h.initial],(continuousOn_const (c := ν)).smul
    (h.continuous.comp (continuous_const.mul continuous_id).continuousOn (scaled_time hν hR)),
    fun t ht => velocity_mul _ (h.solenoidal _ (scaled_time hν hR ht)),
    scaled_energy hν hT hR h.energy_class,scaled_momentum hν hT hR h.momentum,
    ?_,?_,fun t ht => scaled_balance ν h (scaled_time hν hR ht)⟩
  · simp_rw [dissipation_mul]
    exact (scaled_integrable hν hT hR h.dissipation_integrable).const_mul _
  · simp_rw [power_mul]
    exact (scaled_integrable hν hT hR h.power_integrable).const_mul _

end SingleControl.TorusEvolution
