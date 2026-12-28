module
public import SingleControl.Theorems.SimulationWall
public import SingleControl.Theorems.SimulationPeriodic

/-! # Explicit smooth-path versions of the integral impulse estimate -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation
open Set MeasureTheory Auxiliary UniformReturn
open Planar.Interior.SmoothReturn (Through)
open scoped ContDiff
variable {ι : Type} [Fintype ι] {T a b l L R W ε : ℝ}

namespace Bounded
open LocalizedBoundary LocalizedBoundary.Spatial
open Auxiliary.Wall (field)
open UniformReturn.Bounded (Parameters translations End)
open Planar.WallData (region)
open Planar.Interior.Multiple (drive)
open Planar.Linearised.Wall (project)
variable {Ω Γ : Set Plane} {D : ℝ → Plane → Plane} {B : Set (Solenoidal Ω)}

/-- The residual is the genuine projected discrepancy with force F+D. -/
theorem residual_projected (dom : Domain Ω Γ) (q : Parameters Ω l L R T)
    {u : ℝ → Plane → Plane} (hu : Smooth u) (hd : Smooth D) (v : ℝ) :
    residual dom q hu (field dom hd) v =
      project Ω (q.F v + value dom (slice hd v) - balance dom q.ν hu v) := by
  rw [add_sub_right_comm,map_add]
  rfl

/-- One coefficient vector suffices for every smooth comparison velocity
with the indicated spatial bound. -/
theorem simulate_smooth (dom : Domain Ω Γ) (G : ι → X Ω) (hl : 0 < l)
    (hd : Smooth D) (hs : ∀ v ∈ Icc a b, Lions dom (slice hd v))
    (ha : ∀ v ∈ Icc a b, field dom hd v ∈ translations dom G hl L R T)
    (hw : Window T a b) (hW : 0 ≤ W) (hB : IsCompact B) (he : 0 < ε) :
    ∃ (α : ι → ℝ → ℝ) (s t : ℝ), a < s ∧ s < t ∧ t < b ∧
      (∀ i, ContDiff ℝ ∞ (α i) ∧ tsupport (α i) ⊆ Icc s t) ∧
      ∀ q : Parameters Ω l L R T, ∀ x ∈ B, ∃ z, End q.ν a b (drive q.F G α) x z ∧
        ∀ (u : ℝ → Plane → Plane) (hu : Smooth u),
          (∀ v ∈ Icc a b, Lions dom (slice hu v)) →
          (∀ p ∈ closure Ω, ∀ v ∈ Icc a b, Through 1 (u v) p W) →
          ‖z.val - value dom (slice hu b)‖ <
            ε + Real.exp ((∫ v in a..b, magnitude (region dom) hu v) + ε) *
              (‖x.val - value dom (slice hu a)‖ + ((∫ v in a..b,
                ‖project Ω (q.F v + value dom (slice hd v) - balance dom q.ν hu v)‖) + ε)) := by
  obtain ⟨_,hM,hD⟩ := permitted_smooth hd ∅ hs ha
  obtain ⟨α,⟨s,t,hs',hst,ht,hα⟩,h⟩ := simulate dom G hl hD hw hM hW hB
    (0 : C(Unit,Solenoidal Ω)) 0 (by intro j; exact (translations dom G hl L R T).zero_mem) (by simp) he
  refine ⟨α (),s,t,hs',hst,ht,fun i => ⟨hα.smooth () i,hα.support () i⟩,fun q x hx => ?_⟩
  obtain ⟨z,hz,hclose⟩ := h () q x hx
  refine ⟨z,hz,fun u hu hL hb => ?_⟩
  have hc : Comparison dom ∅ (field dom hd) 0 () q W a b (field dom hu)
      (magnitude (region dom) hu) (fun v => ‖residual dom q hu (field dom hd) v‖) := by
    intro s t hs _ ht _
    have hi := Icc_subset_Icc hs ht
    exact ⟨u,hu,fun v hv => hL v (hi hv),fun p hp v hv => hb p hp v (hi hv),
      fun _ _ => rfl,by simp [node],fun _ _ => rfl,fun _ _ => rfl⟩
  have h' := hclose _ _ _ hc
  simp only [ContinuousMap.zero_apply,add_zero,residual_projected dom q hu hd] at h'
  rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm,
    field_value (hL a (left_mem_Icc.mpr hw.2.1.le)),field_value (hL b (right_mem_Icc.mpr hw.2.1.le))] at h'
  exact h'

end Bounded

namespace Periodic
open FlowAnalysis ControlFoundations ControlFoundations.Registry Auxiliary.Torus
open RealSmoothSobolev (SmoothField)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalObservations (physical representativeField)
open PhysicalEnergy (unitCell)
open UniformPeriodic (clock X Parameters view read)
open Planar.FiniteControls (total)
attribute [local irreducible] TorusSobolev.HasOrder
local instance : CompactSpace unitCell := isCompact_iff_compactSpace.mp isCompact_Icc
variable {D : ℝ → SmoothField} {G : ι → SmoothField} {B : Set L2}

/-- The periodic version uses ordinary L² and the original physical force. -/
theorem simulate_smooth (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T)
    (hG : ∀ i, G i ∈ solenoidalFields)
    (hd : Joint D) (hs : ∀ v ∈ Icc a b, D v ∈ solenoidalFields)
    (ha : ∀ v ∈ Icc a b, read (D v) ∈ space (clock hl hle hT R (fun i => read (G i))))
    (hw : Window T a b) (hW : 0 ≤ W) (hB : IsCompact B) (hv : ∀ x ∈ B, Velocity x)
    (he : 0 < ε) :
    ∃ (α : ι → ℝ → ℝ) (s t : ℝ), a < s ∧ s < t ∧ t < b ∧
      (∀ i, ContDiff ℝ ∞ (α i) ∧ tsupport (α i) ⊆ Icc s t) ∧
      ∀ q : Parameters l L R T, ∀ x ∈ B, ∃ U, Solution q.ν (b-a) x
        (fun t => total q.F (fun i => representativeField (G i)) α (a+t)) U ∧
        ∀ (u : ℝ → SmoothField) (hu : Joint u), (∀ v ∈ Icc a b, u v ∈ solenoidalFields) →
          (∀ p ∈ unitCell, ∀ v ∈ Icc a b, Through 1 (u v).val p W) →
          ordinaryL2Norm (U (b-a) - physical (u b)) <
            ε + Real.exp ((∫ v in a..b, magnitude unitCell hu v) + ε) *
              (ordinaryL2Norm (x - physical (u a)) + ((∫ v in a..b, ordinaryL2Norm
                (ForceProjection.project (q.F v + physical (D v) -
                  physical (balance (q.ν/period^2) hu v)))) + ε)) := by
  obtain ⟨_,hM,hD⟩ := permitted_smooth hd ∅ hs ha
  obtain ⟨α,⟨s,t,hs',hst,ht,hα⟩,h⟩ := simulate hl hle hT hG hD hw hM hW hB hv
    (0 : C(Unit,X)) 0 (by intro j; exact (space (clock hl hle hT R (fun i => read (G i)))).zero_mem) (by simp) he
  refine ⟨α (),s,t,hs',hst,ht,fun i => ⟨hα.smooth () i,hα.support () i⟩,fun q x hx => ?_⟩
  obtain ⟨z,rfl⟩ := UniformPeriodic.exists_view (hv x hx)
  obtain ⟨U,hU,hclose⟩ := h () q z hx
  refine ⟨U,hU,fun u hu hL hb => ?_⟩
  have hc : Comparison ∅ D 0 () q W a b (fun v => read (u v))
      (magnitude unitCell hu) (fun v => ordinaryL2Norm (residual q hu D v)) := by
    intro s t hs _ ht _
    have hi := Icc_subset_Icc hs ht
    exact ⟨u,hu,fun v hv => hL v (hi hv),fun p hp v hv => hb p hp v (hi hv),
      fun _ _ => rfl,by simp [node],fun _ _ => rfl,fun _ _ => rfl⟩
  rw [physical_read (hL b (right_mem_Icc.mpr hw.2.1.le)),
    physical_read (hL a (left_mem_Icc.mpr hw.2.1.le))]
  simpa only [ContinuousMap.zero_apply,add_zero,residual] using hclose _ _ _ hc

end Periodic
end SingleControl.Theorems.Simulation
