module
public import SingleControl.Theorems.PrimalTorusReach

/-! # The switch-time approximation with its prescribed mean -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open PhysicalObservations (realization representativeField)
open ForcedEvolution (phase solution_restrict)
open ControlFoundations.WeakGluing (join join_solution join_terminal join_left join_right)
open Planar.Approximation (SignalsOn)
open Planar.Approximation.Periodic (M K Hypothesis)
open Planar.FiniteControls (total)
open Planar.FixedMean
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {ι : Type} [Fintype ι] {G : ι → C(Torus,Registry.Plane)}
  {ν T a b ε : ℝ} {f : ℝ → L2} {x : L2}


open RealSmoothSobolev (SmoothField)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open Planar.TorusCriterion (spanFamily lowerStrong lower_strong_realization)
open Planar.FourierControl (LocallySaturating)
variable {g : ι → SmoothField}

/-- The uniform physical increment gives the hypothesis at every switch
time, with the mean of the original forcing. -/
theorem uniform_hypothesis (hg : ∀ i, g i ∈ solenoidalFields)
    (hz : ∀ i, physicalMean (g i) = 0) (hs : LocallySaturating (spanFamily g))
    (D : Data (fun i => representativeField (g i)) ν T f)
    (hx : Velocity x) {m : ℕ} (hm : 1 ≤ m) :
    Hypothesis (fun i => representativeField (g i)) m ν T x f := by
  intro b hb γ hγ B hB
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB.1
  let j := (ForcedSpace.direction 1).comp ((lowerStrong hm).comp (K m))
  let z : C(B,Phase) := ⟨fun p => meanPath x f b + j p.val,
    continuous_const.add (j.continuous.comp continuous_subtype_val)⟩
  have hz' (p : B) : average (z p) = M x f b := by
    have hj : average (j p.val) = 0 := (erase_eq_self_iff _).mp (erase_direction _)
    change average (meanPath x f b + j p.val) = _
    rw [average.map_add,average_meanPath,hj,add_zero]
  obtain ⟨a,ha,α,hα,h⟩ := reach_phase hg hz hs D hx hb z hz' hγ
  refine ⟨a,ha,α,hα,?_⟩
  intro p
  obtain ⟨v,hv,he⟩ := h p
  refine ⟨v,hv,?_⟩
  change ordinaryL2Norm (v b - realization 1
      ((meanPath x f b).val + (lowerStrong hm (K m p.val)).val)) < γ at he
  rw [(realization 1).map_add,meanPath_physical,lower_strong_realization,← sub_sub] at he
  exact he

end SingleControl.Theorems.PrimalTorus
