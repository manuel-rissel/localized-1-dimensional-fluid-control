module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.WeakComparisonSequence
public import ControlFoundations.TotalForceRegularity
public import ControlFoundations.EnergyComparison

/-!
# Uniqueness of physical energy solutions

Testing the two weak solutions directly against each other is unnecessary.
They are both uniform limits of the same smooth reference sequence. This
argument works for the physical forcing and for every admissible control.
Equality is asserted on the closed time interval, where the solution
definition specifies the evolution.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyComparison

open Set Filter MeasureTheory FlowAnalysis Registry
open PhysicalForcedReference EnergyApproximation
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} {x : L2} {f u w : ℝ → L2} {r : ℕ}

/-- All smooth references converging in the data norms approximate the same
weak solution uniformly in time, in the actual physical L² space. -/
theorem approximation (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) (hu : Solution ν T x f u)
    (v : ℕ → Reference (ν / period ^ 2) T)
    (hx : Tendsto (fun n => velocity (v n) 0) atTop (𝓝 x))
    (hh : Tendsto (fun n => ∫ s in Icc 0 T, ‖drive (v n) s - f s‖ ^ 2) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => velocity (v n)) u atTop (Icc 0 T) :=
  uniform_of_comparison hν hT hf v hx hh
    (fun n _ ht => relative_estimate hν hT hu hf (v n) ht)

/-- Uniqueness in the entire energy class, for the prescribed force. -/
theorem unique (hν : 0 < ν) (hT : 0 < T) (hf : PrescribedForce r T f)
    (hu : Solution ν T x f u) (hw : Solution ν T x f w) : EqOn u w (Icc 0 T) := by
  have hx : Velocity x := hu.initial ▸ hu.solenoidal 0 ⟨le_rfl,hT.le⟩
  obtain ⟨v,hi,hh⟩ := comparison_sequence hν hx hf
  have hm := memLp_data hf.1
  intro t ht
  exact tendsto_nhds_unique ((approximation hν hT hm hu v hi hh).tendsto_at ht)
    ((approximation hν hT hm hw v hi hh).tendsto_at ht)

/-- The controlled motion is unique for the original unprojected input. -/
theorem unique_control (hν : 0 < ν) (hT : 0 < T) (hf : PrescribedForce r T f)
    {ω : Set Torus} {g : Fin 2 → C(Torus, Registry.Plane)} (hg : Registry.Profiles ω g)
    {c : Fin 2 → ℝ → ℝ} (hc : Admissible T c)
    (hu : Solution ν T x (totalForce f g c) u) (hw : Solution ν T x (totalForce f g c) w) :
    EqOn u w (Icc 0 T) :=
  unique hν hT (prescribed_total hf hg hc) hu hw

end ControlFoundations.EnergyComparison
