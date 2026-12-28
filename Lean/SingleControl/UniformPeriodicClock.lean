module
public import SingleControl.UniformPeriodicDirect

/-! # The physical periodic control system, uniform in viscosity, force and incoming energy -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T R B M t d a b c l L : ℝ} {x y z : X} {F G : ℝ → L2}
variable {ι : Type} [Fintype ι] {W : ι → X} {u v : ℝ → ι → ℝ → ℝ}
  {f g : Family l L R T}
variable {K : Set X} {ε η : ℝ}

theorem uniform (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T)
    (hab : Window T a b) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Parameters l L R T, ∀ x y : X, ‖x‖ ≤ M → dist x y < δ →
      dist (idle hl a b q x) (idle hl a b q y) < ε := by
  obtain ⟨C,hC,h⟩ := idle_bound hl hle hT R M
  refine ⟨ε / C,div_pos hε hC,fun q x y hx hxy => ?_⟩
  exact (h hab q x y hx).trans_lt ((lt_div_iff₀' hC).mp hxy)

def clock (hl : 0 < l) (hle : l ≤ L) (hT : 0 < T) (R : ℝ) (W : ι → X) :
    Clock X (Parameters l L R T) T where
  idle := idle hl
  reach := reach W l L R T
  free := free hl
  merge := fun hab hbc => merge hab hbc
  reparam := fun _ => reparam
  short := short hl
  earlier := fun hab _ hf K hK M _ => earlier hl hle hab hf K hK M
  uniform := fun hab _ _ _ hε => uniform hl hle hT hab hε

variable {hl : 0 < l} {hle : l ≤ L} {hT : 0 < T}

theorem prescribed {D : ι → ℝ} {w : SmoothField} (hw : w ∈ solenoidalFields)
    (hD : physical w = ∑ i, D i • view (W i)) :
    Available (clock hl hle hT R W) (state w hw) := by
  intro K hK M ε hM hε
  obtain ⟨δ,hδ,h⟩ := direct (L := L) (R := R) (T := T) hl hw hD hK hM hε
  refine ⟨δ,hδ,fun a b hab hd => ?_⟩
  obtain ⟨g,hg⟩ := ramp hab.2.1
  obtain ⟨f,hf⟩ := acts hl W hab (hg.commands D) (L := L) (R := R)
  refine ⟨f,⟨_,hg.commands D,hf⟩,fun α hα q x hx => ?_⟩
  exact h a b hab hd g hg α hα q x hx _ (hf α q x)

theorem index_mem (i : ι) {w : SmoothField} (hw : w ∈ solenoidalFields)
    (hi : W i = state w hw) : W i ∈ space (clock hl hle hT R W) := by
  classical
  apply mem_space.mpr
  suffices h : Available (clock hl hle hT R W) (state w hw) by exact hi.symm ▸ h
  apply prescribed (D := fun j => if j = i then 1 else 0) hw
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl,one_smul,hi,view_state]
  · intro j _ hj
    rw [ite_eq_right hj,zero_smul]
  simp

end SingleControl.UniformPeriodic
