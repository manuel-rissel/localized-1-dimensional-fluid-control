module
public import SingleControl.UniformReturnDirect
public import Planar.FixedWall.Space

/-! The bounded-domain clock and its uniform translation space. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}

def clock (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l) (L R T : ℝ) :
    Clock (Solenoidal Ω) (Parameters Ω l L R T) T where
  idle := idle dom hl
  reach := reach w l L R T
  free := free dom hl
  merge hab hbc := merge dom hl hab hbc
  reparam _ := reparam
  short := short dom hl
  earlier hab := earlier dom hl hab
  uniform hab := uniform dom hl hab

def translations (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l) (L R T : ℝ) :=
  space (clock dom w hl L R T)

theorem available_iff {hl : 0 < l} {z : Solenoidal Ω} :
    z ∈ translations dom w hl L R T ↔
    ∀ B : Set (Solenoidal Ω), IsCompact B → ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a b, Window T a b → b-a < δ →
        ∃ u, Commands a b u ∧ ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters Ω l L R T,
          ∀ x ∈ B, ∃ y, End q.ν a b (Multiple.drive q.F w (u α)) x y ∧
            dist y (x + α • z) < ε := by
  rw [translations,mem_space]
  constructor
  · intro h B hB M ε hM hε
    obtain ⟨δ,hδ,h⟩ := h B hB M ε hM hε
    refine ⟨δ,hδ,fun a b hab hd => ?_⟩
    obtain ⟨f,⟨u,hu,hf⟩,he⟩ := h a b hab hd
    exact ⟨u,hu,fun α hα q x hx => ⟨_,hf α q x,he α hα q x hx⟩⟩
  intro h B hB M ε hM hε
  obtain ⟨δ,hδ,h⟩ := h B hB M ε hM hε
  refine ⟨δ,hδ,fun a b hab hd => ?_⟩
  obtain ⟨u,hu,h⟩ := h a b hab hd
  obtain ⟨f,hf⟩ := acts (L := L) (R := R) dom hl w hab hu
  refine ⟨f,⟨u,hu,hf⟩,fun α hα q x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := h α hα q x hx
  rwa [(hf α q x).unique hy dom (hl.trans_le q.band.1) hab (drive_mem q w hu α)]

theorem direct_mem (dom : Domain Ω Γ) (hl : 0 < l)
    {D : Data Ω} {d : ι → ℝ} (hD : D ∈ valid dom)
    (hd : curlVelocity dom D.1 = ∑ i, d i • val Ω (w i)) :
    energy Ω (state dom D) ∈ translations dom w hl L R T := by
  apply mem_space.mpr
  intro B hB M ε hM hε
  obtain ⟨δ,hδ,h⟩ := direct (L := L) (R := R) (T := T) dom hl hD hd hB hM hε
  refine ⟨δ,hδ,fun a b hab he => ?_⟩
  obtain ⟨g,hg⟩ := ramp hab.2.1
  obtain ⟨f,hf⟩ := acts (L := L) (R := R) dom hl w hab (hg.commands d)
  exact ⟨f,⟨_,hg.commands d,hf⟩,fun α hα q x hx =>
    h a b hab he g hg α hα q x hx _ (hf α q x)⟩

theorem profile_mem (dom : Domain Ω Γ) (hl : 0 < l)
    (hw : FixedWall.Profiles w) (i : ι) :
    energy Ω (w i) ∈ translations dom w hl L R T := by
  classical
  let Q : TestSpace Ω := ⟨_,(hw.tests dom i).1⟩
  have he : state dom (pack dom Q) = w i := reconstruction_curl _ _
  rw [← he]
  apply direct_mem dom hl (d := fun j => if j = i then (1:ℝ) else 0) (pack_valid dom Q)
  change val Ω (state dom (pack dom Q)) = _
  simp [he]

end Bounded
end SingleControl.UniformReturn
