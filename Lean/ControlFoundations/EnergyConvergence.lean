module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.EnergyApproximation
public import ControlFoundations.EnergyCompletion
public import ControlFoundations.ForcedEnergyCauchy

/-!
# Energy convergence of smooth forced solutions

A smooth approximate solution is specified at each index. Convergence of
the initial data in L² and of the forces in L² in space and time suffice.
All estimates are made before taking the limit of the weak equations.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyApproximation

open Set Filter MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev PhysicalPhaseSpace PhysicalForcedReference
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} {x : L2} {f : ℝ → L2}

def velocity (v : Reference (ν / period ^ 2) T) : ℝ → L2 := fun t => physical (v.state t)
def drive (v : Reference (ν / period ^ 2) T) : ℝ → L2 := fun t => physical (field v.force t)

theorem convergence (hν : 0 < ν) (hT : 0 < T)
    (v : ℕ → Reference (ν / period ^ 2) T)
    (hx : Tendsto (fun n => velocity (v n) 0) atTop (𝓝 x))
    (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (hh : Tendsto (fun n => ∫ t in Icc 0 T, ‖drive (v n) t - f t‖ ^ 2) atTop (𝓝 0))
    (hs : ∀ n, Solution ν T (velocity (v n) 0) (drive (v n)) (velocity (v n))) :
    ∃ u : ℝ → L2, Solution ν T x f u ∧
      TendstoUniformlyOn (fun n => velocity (v n)) u atTop (Icc 0 T) ∧
      Tendsto (fun n => ∫ t in Icc 0 T, hsNorm 1 (velocity (v n) t - u t) ^ 2)
        atTop (𝓝 0) := by
  have h := ForcedEnergyEstimate.reference_cauchy
    (div_pos hν (sq_pos_of_pos period_pos)) hT v
    (initial_cauchy (fun n => (v n).state 0) hx)
    (force_cauchy hf (fun n => (v n).force) hh)
  have hc : UniformCauchySeqOn (fun n => velocity (v n)) atTop (Icc 0 T) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := h _ (div_pos hε period_pos)
    refine ⟨N,fun n hn k hk t ht => ?_⟩
    rw [dist_eq_norm,velocity,velocity,norm_physical,mul_comm]
    exact (lt_div_iff₀ period_pos).mp (hN n hn k hk t ht).1
  have he : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ t in Icc 0 T, hsNorm 1 (velocity (v n) t - velocity (v k) t) ^ 2) < ε := by
    intro ε hε
    have hp := sq_pos_of_pos (sq_pos_of_pos period_pos)
    obtain ⟨N,hN⟩ := h _ (div_pos hε hp)
    refine ⟨N,fun n hn k hk => ?_⟩
    simp only [velocity,hs_physical,mul_pow,integral_const_mul]
    rw [mul_comm]
    exact (lt_div_iff₀ hp).mp (hN n hn k hk 0 ⟨le_rfl,hT.le⟩).2
  obtain ⟨u,hu,hm,hl⟩ := EnergyLimit.complete (fun n => (hs n).energy_class) hc he
  have h0 : u 0 = x := tendsto_nhds_unique (hu.tendsto_at ⟨le_rfl,hT.le⟩) hx
  have hsol := EnergyLimit.solution hT hs hu (fun n => memLp_family T (v n).force) hf hh hm hl
  rw [h0] at hsol
  exact ⟨u,hsol,hu,hl⟩

end ControlFoundations.EnergyApproximation
