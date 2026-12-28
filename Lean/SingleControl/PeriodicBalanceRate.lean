module
public import SingleControl.PeriodicBalanceCancel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A square-integrable bound on the weak right-hand sides -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicBalance
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations
open RealSmoothSobolev (SmoothField realize periodic)
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open SingleControl.WeakTorus
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

def rate (ν : ℝ) (z : V1) (g : L2) : ℝ :=
  ‖g‖ + |ν| * (2 * ‖z.val‖ * 2) + nonlinear z

theorem curl_sub (v w : H1) : curl (v - w) = curl v - curl w := by
  unfold curl
  rw [map_sub,map_sub]
  rfl

private theorem bound (ν : ℝ) (z : V1) (g : L2) (u : H1) (s : ℝ)
    (hs : |s| ≤ nonlinear z * ‖u‖) :
    |pairing g u.val - ν * curlPair z.val u + s| ≤ rate ν z g * ‖u‖ := by
  have hp : |pairing g u.val| ≤ ‖g‖ * ‖u‖ :=
    (PhysicalEnergyEvolution.abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (base_norm u) (norm_nonneg _))
  have hc : |ν * curlPair z.val u| ≤ |ν| * (2 * ‖z.val‖ * 2) * ‖u‖ := by
    rw [abs_mul,mul_assoc |ν|,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((PhysicalEnergyEvolution.abs_real_inner_le_norm _ _).trans
      ?_) (abs_nonneg _)
    exact mul_le_mul (curl_bound _) (curl_bound _) (norm_nonneg _) (by positivity)
  rw [rate,add_mul,add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hp hc)) hs)

theorem rhs_bound (ν : ℝ) (z : V1) (g : L2) (v : V1) :
    |rhs ν z g v| ≤ rate ν z g * ‖v.val‖ :=
  bound ν z g v.val _ (stress_estimate z v)

theorem rhs_difference (ν : ℝ) (z : V1) (g : L2) (v w : V1) :
    |rhs ν z g v - rhs ν z g w| ≤ rate ν z g * dist v w := by
  have hd : dist v w = ‖v.val - w.val‖ := dist_eq_norm v.val w.val
  have h := stress_increment z v w
  rw [hd] at h ⊢
  have hb := bound ν z g (v.val - w.val) _ h
  rw [curlPair,curl_sub,inner_sub_right,Complex.sub_re,
    show pairing g (v.val - w.val).val = pairing g v.val.val - pairing g w.val.val from by
      unfold pairing
      change (inner ℂ g (v.val.val - w.val.val)).re = _
      erw [inner_sub_right,Complex.sub_re]] at hb
  refine le_trans (le_of_eq ?_) hb
  unfold rhs curlPair
  congr 1
  ring

variable {T : ℝ} {f u : ℝ → L2} {y : ℝ → V1}
local notation "μ" => volume.restrict (Icc (0:ℝ) T)

theorem rate_mem (ν : ℝ) (hu : ContinuousOn u (Icc 0 T)) (hf : MemLp f 2 μ)
    (hr : Represents T u y) : MemLp (fun t => rate ν (y t) (f t)) 2 μ := by
  have h₀ : MemLp (fun t => ‖(y t).val.val‖) ⊤ μ := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    have hv : MemLp u ⊤ μ := MemLp.of_bound (hu.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono hC)
    exact (memLp_congr_ae hr.2).mpr hv |>.norm
  have he : MemLp (fun t => nonlinear (y t)) 2 μ := (h₀.const_mul factor).mul hr.1.norm
  exact (hf.norm.add (((hr.1.norm.const_mul 2).mul_const 2).const_mul |ν|)).add he

theorem dense_range (hr : Represents T u y) :
    ∃ D : Set V1, D.Countable ∧ ∀ᵐ t ∂μ, y t ∈ closure D := by
  obtain ⟨S,hS,h⟩ := hr.1.aestronglyMeasurable.isSeparable_ae_range
  obtain ⟨N,hN,hc,hd⟩ := (hS.mono (inter_subset_left (s := S) (t := V1))).exists_countable_dense_subset
  refine ⟨Subtype.val ⁻¹' N, hc.preimage Subtype.val_injective,?_⟩
  filter_upwards [h] with t ht
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w,hw,he⟩ := Metric.mem_closure_iff.mp (hd ⟨ht,(y t).property⟩) ε hε
  exact ⟨⟨w,(hN hw).2⟩,hw,he⟩

end SingleControl.PeriodicBalance
