module
public import Boundary.CausalEnergy
public import SingleControl.ResetEvolutionStability
public import SingleControl.ResetEvolutionDelay
public import Boundary.TerminalValue
import Mathlib.Tactic.Positivity

/-! # Uniform fourth moment of the curl on a free interval -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Smoothing
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {ν K T B D C L E R : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- The enstrophy budget bounds the full space-time fourth power.
The reference initial velocity can vary throughout the ball. -/
theorem strong_four (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hr : (∫ t in Icc 0 T, ‖F t‖^2) ≤ R) (hB : 0 ≤ B)
    {z : X Ω} (hbudget : ‖curl Ω z‖^2 + ν⁻¹ * R ≤ B)
    {a : EnergyVelocity Ω ν T x F} (p : CurlPath a) (hz : val Ω z = x) :
    (∫ t in Icc 0 T, (scalarFour (p.z t))^4) ≤ ladyConstant^2 * B * (B/ν) := by
  subst x
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖p.z t‖^2 + ν * (∫ r in Ioc (0:ℝ) t, ‖p.G r‖^2) ≤ B := by
    have hs : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hi : (∫ r in Ioc 0 t, ‖F r‖^2) ≤ ∫ r in Icc 0 T, ‖F r‖^2 :=
      integral_mono_measure (Measure.restrict_mono_set _ hs)
        (Eventually.of_forall fun _ => sq_nonneg _) (hf.integrable_norm_pow (by norm_num))
    exact (p.causal_energy dom hν hf t ht).trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left (hi.trans hr) (inv_nonneg.mpr hν.le)) _).trans hbudget)
  have hd : (∫ t in Icc 0 T, ‖p.G t‖^2) ≤ B/ν := by
    rw [integral_Icc_eq_integral_Ioc,le_div_iff₀ hν,mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (he T (right_mem_Icc.mpr hT.le))
  have hi : Integrable (fun t => (scalarFour (p.z t))^4) τ := by
    simpa only [← pow_mul,show 2 * 2 = (4:ℕ) by rfl] using p.four_memLp.integrable_sq
  have hj : Integrable (fun t => ‖p.G t‖^2) τ := p.dissipation.integrable_norm_pow (by norm_num)
  refine (integral_mono_ae hi (hj.const_mul (ladyConstant^2 * B)) ?_).trans ?_
  · filter_upwards [p.gradient,ae_restrict_mem measurableSet_Icc] with t hg ht
    have hz : ‖p.z t‖^2 ≤ B := (le_add_of_nonneg_right
      (mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _))).trans (he t ht)
    exact hg.lady.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (sq_nonneg _)) (sq_nonneg _))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg _) hB)

end SingleControl.Theorems.Smoothing
