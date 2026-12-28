module
public import SingleControl.UniformReturnData

/-! One smooth control family for all initial data, viscosities and loads. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}

theorem drive_mem (q : Parameters Ω l L R T) (w : ι → X Ω) (hu : Commands a b u) (α : ℝ) :
    MemLp (Multiple.drive q.F w (u α)) 2 τ := by
  have hc : Continuous (fun t => ∑ i, u α i t • val Ω (w i)) := by
    simpa only [Function.comp_def,zero_add] using
      (hu.load (fun i => val Ω (w i)) 0).comp
        (continuous_const (y := α) |>.prodMk (continuous_id' (X := ℝ)))
  exact q.mem.add (hc.continuousOn.memLp_of_subset_isCompact isCompact_Icc
    measurableSet_Icc (Subset.refl _))

def Acts (w : ι → X Ω) (a b : ℝ) (u : ℝ → ι → ℝ → ℝ) (f : Family Ω l L R T) : Prop :=
  ∀ α q x, End q.ν a b (Multiple.drive q.F w (u α)) x (f α q x)

def reach (w : ι → X Ω) (l L R T a b : ℝ) : Set (Family Ω l L R T) :=
  {f | ∃ u, Commands a b u ∧ Acts w a b u f}

variable {f g : Family Ω l L R T}

theorem acts (dom : Domain Ω Γ) (hl : 0 < l) (w : ι → X Ω)
    (hab : Window T a b) (hu : Commands a b u) :
    ∃ f : Family Ω l L R T, Acts w a b u f := by
  have he (α : ℝ) (q : Parameters Ω l L R T) (x : Solenoidal Ω) :=
    exists_end dom (hl.trans_le q.band.1) hab (drive_mem q w hu α) x
  choose f hf using he
  exact ⟨f,hf⟩

theorem merge (dom : Domain Ω Γ) (hl : 0 < l) (hab : Window T a b) (hbc : Window T b c)
    (hf : f ∈ reach w l L R T a b) (hg : g ∈ reach w l L R T b c) :
    (fun α q x => g α q (f α q x)) ∈ reach w l L R T a c := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨v,hv,hg⟩ := hg
  refine ⟨u+v,hu.merge hv,fun α q x => ?_⟩
  apply End.merge _ _ dom (hl.trans_le q.band.1) hab hbc (drive_mem q w (hu.merge hv) α)
    (y := f α q x)
  · apply (hf α q x).congr
    intro t ht
    simp only [Multiple.drive,hv.left (u := u) α _ ht.2]
  · apply (hg α q (f α q x)).congr
    intro t ht
    simp only [Multiple.drive,hu.right (v := v) α _ ht.1]

theorem reparam (hf : f ∈ reach w l L R T a b) (A : C(ℝ,ℝ)) :
    (fun α => f (A α)) ∈ reach w l L R T a b := by
  obtain ⟨u,hu,hf⟩ := hf
  exact ⟨_,hu.reparam A,fun α => hf (A α)⟩

def idle (dom : Domain Ω Γ) (hl : 0 < l) (a b : ℝ) (q : Parameters Ω l L R T)
    (x : Solenoidal Ω) : Solenoidal Ω := by
  classical
  exact if hab : Window T a b
    then (exists_end dom (hl.trans_le q.band.1) hab q.mem x).choose else x

theorem idle_end (dom : Domain Ω Γ) (hl : 0 < l) (hab : Window T a b)
    (q : Parameters Ω l L R T) (x : Solenoidal Ω) :
    End q.ν a b q.F x (idle dom hl a b q x) := by
  rw [idle,dite_eq_left hab]
  exact (exists_end dom (hl.trans_le q.band.1) hab q.mem x).choose_spec

theorem free (dom : Domain Ω Γ) (hl : 0 < l) (hab : Window T a b) :
    (fun _ => idle dom hl a b) ∈ reach w l L R T a b := by
  refine ⟨0,Commands.zero hab.2.1,fun α q x => (idle_end dom hl hab q x).congr ?_⟩
  intro t _
  exact (Multiple.drive_eq q.F w (a := (0 : ℝ → ι → ℝ → ℝ) α) (t := t) (fun _ => rfl)).symm

end Bounded
end SingleControl.UniformReturn
