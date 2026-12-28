module
public import SingleControl.PeriodicBalanceRate
public import SingleControl.PeriodicBalanceExtend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Automatic balance for weak periodic velocities -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicBalance
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations
open RealSmoothSobolev (SmoothField realize periodic)
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open SingleControl.WeakTorus
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

/-- The manuscript definition, with no energy balance or inequality imposed.
Time is measured from the initial point of the interval. -/
structure Equation (ν T : ℝ) (x : L2) (f u : ℝ → L2) (y : ℝ → V1) : Prop where
  initial : u 0 = x
  continuous : ContinuousOn u (Icc 0 T)
  solenoidal : ∀ t ∈ Icc 0 T, Velocity (u t)
  energy : Represents T u y
  weak : ∀ (v : V1) (χ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ → tsupport χ ⊆ Ioo 0 T →
    (∫ t in Ioo 0 T, deriv χ t * pairing (u t) v.val.val + χ t *
      (pairing (f t) v.val.val - ν * curlPair (y t).val v.val + stress (y t) v)) = 0

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2} {y : ℝ → V1}
local notation "μ" => volume.restrict (Icc (0:ℝ) T)

theorem Equation.mem (h : Equation ν T x f u y) : MemL2Hs 1 T u :=
  ForceBochner.memL2Hs_iff.mpr ⟨fun t => (y t).val,h.energy⟩

theorem Equation.smooth (h : Equation ν T x f u y) (hT : 0 < T)
    (hf : MemLp f 2 μ) : Registry.Momentum ν T u f :=
  (momentum_iff hT h.continuous hf h.energy).mpr h.weak

theorem Equation.diagonal (h : Equation ν T x f u y) :
    (fun t => rhs ν (y t) (f t) (y t)) =ᵐ[μ]
      (fun t => pairing (f t) (u t) - ν * dissipation (u t)) := by
  filter_upwards [h.energy.2] with t ht
  rw [PeriodicBalance.diagonal]
  exact congrArg (fun w => pairing (f t) w - ν * dissipation w) ht

theorem Equation.balance (h : Equation ν T x f u y) (hT : 0 < T)
    (hf : MemLp f 2 μ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖u t‖^2 + 2 * ν * (∫ s in (0:ℝ)..t, dissipation (u s)) =
      ‖x‖^2 + 2 * (∫ s in (0:ℝ)..t, pairing (f s) (u s)) := by
  have hi := EnergyLimit.power_integrable hf (EnergyLimit.memLp_of_energy h.mem)
  have hd := EnergyLimit.dissipation_integrable h.mem
  have ha := rate_mem ν h.continuous hf h.energy
  have hp := primitive_of_momentum (h.smooth hT hf) hf h.energy
  have he := interval_chain (G := fun t v => rhs ν (y t) (f t) v)
    h.continuous ha (fun v => (hp v).1)
    (fun t => rhs_bound ν (y t) (f t)) (fun t => rhs_difference ν (y t) (f t))
    h.energy.1 ((hi.sub (hd.const_mul ν)).congr h.diagonal.symm)
    h.energy.2 (fun v => (hp v).2) (dense_range h.energy) ht
  have hf' : (∫ s in (0:ℝ)..t, rhs ν (y s) (f s) (y s)) =
      ∫ s in (0:ℝ)..t, pairing (f s) (u s) - ν * dissipation (u s) := by
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) h.diagonal)
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hij := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (IntegrableOn.mono_set hi hs)
  have hdj := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hd.mono_set hs)
  rw [h.initial,hf',intervalIntegral.integral_sub hij (hdj.const_mul ν),
    intervalIntegral.integral_const_mul] at he
  linarith only [he]

theorem Equation.solution (h : Equation ν T x f u y) (hT : 0 < T)
    (hf : MemLp f 2 μ) : Solution ν T x f u where
  initial := h.initial
  continuous := h.continuous
  solenoidal := h.solenoidal
  energy_class := h.mem
  momentum := h.smooth hT hf
  dissipation_integrable := EnergyLimit.dissipation_integrable h.mem
  power_integrable := EnergyLimit.power_integrable hf (EnergyLimit.memLp_of_energy h.mem)
  balance := h.balance hT hf

theorem solution_iff (hT : 0 < T) (hf : MemLp f 2 μ) :
    Solution ν T x f u ↔ ∃ y, Equation ν T x f u y := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := representative_exists h
    exact ⟨z,h.initial,h.continuous,h.solenoidal,hz,distribution h hf hz⟩
  · rintro ⟨z,hz⟩
    exact hz.solution hT hf

end SingleControl.PeriodicBalance
