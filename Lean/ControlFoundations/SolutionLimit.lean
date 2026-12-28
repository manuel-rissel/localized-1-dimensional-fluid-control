module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.EnergyLimit
public import ControlFoundations.WeakLimit

/-!
# Closure of the physical solution class

Take limits in the velocity, the tested momentum equations and the
integrated energy law. Both the initial trace and the force may vary.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyLimit

open Set Filter MeasureTheory Registry
open scoped Topology

/-- The physical weak solution class is closed in the energy topology
for strongly convergent L² forces. -/
theorem solution {ν T : ℝ} {uₙ hₙ : ℕ → ℝ → L2} {u h : ℝ → L2}
    (hT : 0 < T) (hsol : ∀ n, Solution ν T (uₙ n 0) (hₙ n) (uₙ n))
    (hu : TendstoUniformlyOn uₙ u atTop (Icc 0 T))
    (hf : ∀ n, MemLp (hₙ n) 2 (volume.restrict (Icc 0 T)))
    (hf' : MemLp h 2 (volume.restrict (Icc 0 T)))
    (hh : Tendsto (fun n => ∫ s in Icc 0 T, ‖hₙ n s - h s‖ ^ 2) atTop (𝓝 0))
    (hm : MemL2Hs 1 T u)
    (hlim : Tendsto (fun n => ∫ s in Icc 0 T, hsNorm 1 (uₙ n s - u s) ^ 2) atTop (𝓝 0)) :
    Solution ν T (u 0) h u := by
  have hcₙ := fun n => (hsol n).continuous
  have hc := hu.continuousOn (Eventually.of_forall hcₙ).frequently
  exact
    { initial := rfl
      continuous := hc
      solenoidal := WeakLimit.solenoidal hu (fun n => (hsol n).solenoidal)
      energy_class := hm
      momentum := WeakLimit.momentum hT (fun n => (hsol n).momentum) hcₙ hc hu hf hf' hh
      dissipation_integrable := dissipation_integrable hm
      power_integrable := power_integrable hf' (memLp_of_energy hm)
      balance := balance hsol hu hf hf' hh hm hlim }

end ControlFoundations.EnergyLimit
