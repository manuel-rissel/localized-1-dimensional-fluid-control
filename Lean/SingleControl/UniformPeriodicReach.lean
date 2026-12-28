module
public import SingleControl.UniformPeriodicLoad

/-! # Reachable sheets with common scalar coefficients -/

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

def Acts (W : ι → X) (a b : ℝ) (u : ℝ → ι → ℝ → ℝ) (f : Family l L R T) : Prop :=
  ∀ α q x, End q.ν a b (drive q.F W (u α)) x (f α q x)

def reach (W : ι → X) (l L R T a b : ℝ) : Set (Family l L R T) :=
  {f | ∃ u, Commands a b u ∧ Acts W a b u f}

theorem acts (hl : 0 < l) (W : ι → X)
    (hab : Window T a b) (hu : Commands a b u) :
    ∃ f : Family l L R T, Acts W a b u f := by
  have he (α : ℝ) (q : Parameters l L R T) (x : X) :=
    exists_end (hl.trans_le q.band.1) hab (drive_mem q W hu α) x
  choose f hf using he
  exact ⟨f,hf⟩

theorem merge (hab : Window T a b) (hbc : Window T b c)
    (hf : f ∈ reach W l L R T a b) (hg : g ∈ reach W l L R T b c) :
    (fun α q x => g α q (f α q x)) ∈ reach W l L R T a c := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨v,hv,hg⟩ := hg
  refine ⟨u+v,hu.merge hv,fun α q x =>
    End.merge (y := f α q x) ?_ ?_ hab.2.1 hbc.2.1⟩
  · apply (hf α q x).congr
    intro t ht
    simp only [drive,hv.left (u := u) α _ ht.2]
  · apply (hg α q (f α q x)).congr
    intro t ht
    simp only [drive,hu.right (v := v) α _ ht.1]

theorem reparam (hf : f ∈ reach W l L R T a b) (A : C(ℝ,ℝ)) :
    (fun α => f (A α)) ∈ reach W l L R T a b := by
  obtain ⟨u,hu,hf⟩ := hf
  exact ⟨_,hu.reparam A,fun α => hf (A α)⟩

def idle (hl : 0 < l) (a b : ℝ) (q : Parameters l L R T) (x : X) : X := by
  classical
  exact if hab : Window T a b
    then (exists_end (hl.trans_le q.band.1) hab q.input x).choose else x

theorem idle_end (hl : 0 < l) (hab : Window T a b)
    (q : Parameters l L R T) (x : X) :
    End q.ν a b q.F x (idle hl a b q x) := by
  rw [idle,dite_eq_left hab]
  exact (exists_end (hl.trans_le q.band.1) hab q.input x).choose_spec

theorem free (hl : 0 < l) (hab : Window T a b) :
    (fun _ => idle hl a b) ∈ reach W l L R T a b := by
  refine ⟨0,Commands.zero hab.2.1,fun α q x => (idle_end hl hab q x).congr ?_⟩
  intro t _
  simp [drive]

end SingleControl.UniformPeriodic
