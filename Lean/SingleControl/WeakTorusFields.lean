module
public import SingleControl.WeakTorusFourier
public import SingleControl.WeakTorusStress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Solenoidal representatives and estimates for the scalar equation -/

@[expose] public noncomputable section
namespace SingleControl.WeakTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2} {y : ℝ → V1}

/-- Time representative in the full H¹ test class. -/
def Represents (T : ℝ) (u : ℝ → L2) (y : ℝ → V1) : Prop :=
  MemLp (fun t => (y t).val) 2 (volume.restrict (Icc 0 T)) ∧
    (fun t => (y t).val.val) =ᵐ[volume.restrict (Icc 0 T)] u

theorem zero_mem : (0 : H1) ∈ V1 := by
  change Velocity 0
  constructor
  · intro i
    filter_upwards [Lp.coeFn_zero ℂ 2 haar] with q hq
    change (starRingEnd ℂ) ((0 : Lp ℂ 2 haar) q) = (0 : Lp ℂ 2 haar) q
    rw [hq]
    exact map_zero (starRingEnd ℂ)
  · intro φ _
    apply Finset.sum_eq_zero
    intro i _
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℂ 2 haar] with q hq
    change _ * ((0 : Lp ℂ 2 haar) q) = (0 : ℂ)
    rw [hq]
    exact mul_zero _

theorem representative_exists (s : Solution ν T x f u) : ∃ y, Represents T u y := by
  classical
  obtain ⟨w,hw,he⟩ := ForceBochner.memL2Hs_iff.mp s.energy_class
  let z : ℝ → V1 := fun t => if h : w t ∈ V1 then ⟨w t,h⟩ else ⟨0,zero_mem⟩
  have hz : (fun t => (z t).val) =ᵐ[volume.restrict (Icc 0 T)] w := by
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t ht ht'
    have hv : w t ∈ V1 := by
      change Velocity (w t).val
      exact (show (w t).val = u t from ht).symm ▸ s.solenoidal t ht'
    simp only [z,dite_eq_left hv]
  refine ⟨z,(memLp_congr_ae hz).mpr hw,?_⟩
  filter_upwards [hz,he] with t ht he'
  exact (congrArg Subtype.val ht).trans he'

theorem curl_bound (z : H1) : ‖curl z‖ ≤ 2 * ‖z‖ := by
  let w := PeriodRealSobolev.normalize period_pos ((1 : ℕ) : ℝ) z
  have h : ‖z‖ = period * ‖w‖ := by
    have he := PeriodRealSobolev.norm_rescale period_pos ((1 : ℕ) : ℝ) w
    rw [show PeriodRealSobolev.rescale period_pos ((1 : ℕ) : ℝ) w = z from
      PeriodRealSobolev.rescale_normalize _ _ _] at he
    exact he
  calc
    _ ≤ ‖SmoothVorticity.curlNat 0 w‖ :=
      TorusSobolev.underlying_norm_le (Nat.cast_nonneg 0) _
    _ ≤ 4 * Real.pi * ‖w‖ := SmoothVorticity.curlNat_norm_le 0 w
    _ = _ := by rw [h]; unfold period; ring

def rhs (ν : ℝ) (z : V1) (g : L2) (v : V1) : ℝ :=
  pairing g v.val.val - ν * curlPair z.val v.val + stress z v

theorem pairing_limit (g : L2) (v : V1) {a : ℕ → SmoothField}
    (ha : Tendsto (fun n => smooth (a n)) atTop (𝓝 v.val)) :
    Tendsto (fun n => pairing g (toL2 (test (a n)))) atTop (𝓝 (pairing g v.val.val)) := by
  simp only [smooth_l2]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := g)).inner (𝕜 := ℂ) ((continuous_val.tendsto _).comp ha))

theorem rhs_limit (ν : ℝ) (z v : V1) (g : L2) {a : ℕ → SmoothField}
    (ha : Tendsto (fun n => smooth (a n)) atTop (𝓝 v.val)) :
    Tendsto (fun n => testedRHS ν z.val.val g (test (a n))) atTop (𝓝 (rhs ν z g v)) := by
  have hc : Tendsto (fun n => curlPair z.val (smooth (a n))) atTop (𝓝 (curlPair z.val v.val)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := curl z.val)).inner (𝕜 := ℂ)
        ((curl_continuous.tendsto v.val).comp ha))
  simp only [testedRHS,diffusion_eq _ z.property]
  exact ((pairing_limit g v ha).sub (hc.const_mul ν)).add (stress_limit z v a ha)

def envelope (ν M : ℝ) (z : V1) (g : L2) : ℝ :=
  ‖g‖ * M + |ν| * (2 * ‖z.val‖ * (2*M)) + factor * ‖z.val‖^2 * M

theorem smooth_bound (ν M : ℝ) (z : V1) (g : L2) (a : SmoothField) (ha : ‖smooth a‖ ≤ M) :
    ‖testedRHS ν z.val.val g (test a)‖ ≤ envelope ν M z g := by
  have hp : |pairing g (toL2 (test a))| ≤ ‖g‖ * M := by
    rw [smooth_l2]
    exact (PhysicalEnergyEvolution.abs_real_inner_le_norm g _).trans (mul_le_mul_of_nonneg_left
      ((PeriodRealSobolev.underlying_norm_le period_pos (Nat.cast_nonneg 1) _).trans ha)
        (norm_nonneg _))
  have hc : |ν * diffusion z.val.val (test a)| ≤ |ν| * (2 * ‖z.val‖ * (2*M)) := by
    rw [abs_mul,diffusion_eq _ z.property]
    refine mul_le_mul_of_nonneg_left ((PhysicalEnergyEvolution.abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    exact mul_le_mul (curl_bound z.val) ((curl_bound _).trans
      (mul_le_mul_of_nonneg_left ha (by norm_num))) (norm_nonneg _) (by positivity)
  have hs := (stress_bound _ z.property a).trans
    (mul_le_mul_of_nonneg_left ha (mul_nonneg factor_nonneg (sq_nonneg _)))
  unfold testedRHS
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hp hc)) hs)

theorem envelope_integrable (ν M : ℝ) (hr : Represents T u y)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn (fun t => envelope ν M (y t) (f t)) (Icc 0 T) := by
  have hs := hr.1.integrable (by norm_num)
  have hp : MemLp (fun t => (y t).val) (↑(2:ℕ)) (volume.restrict (Icc 0 T)) := by
    simpa only [Nat.cast_ofNat] using hr.1
  exact (((hf.integrable (by norm_num)).norm.mul_const M).add
    (((hs.norm.const_mul 2).mul_const (2*M)).const_mul |ν|)).add
    (((hp.integrable_norm_pow (by decide)).const_mul factor).mul_const M)

end SingleControl.WeakTorus
