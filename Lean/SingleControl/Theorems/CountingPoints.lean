module

public import SingleControl.Theorems.CountingQuotient
public import SingleControl.Theorems.CountingDisks
public import SingleControl.DiskMixedTorus
import Mathlib.Tactic.Linarith

/-! # At most twice the scalar codimension many exceptional centers -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Shifts TwoDisk
open scoped Function ContDiff

variable {O : Set Plane} {M : Submodule ℝ (Scalar O)}

/-- A locally saturating neighborhood must be an embedded disk with its
closure in the chart. Its diameter is also taken smaller than one. -/
def exceptional (O : Set Plane) (L : Set Plane → Prop) : Set Plane :=
  {p ∈ O | ¬∃ r, 0 < r ∧ 2*r < 1 ∧ closure (disk p r) ⊆ O ∧ L (disk p r)}

/-- The exact family of pairs considered in a disk of radius 4ρ. -/
def Translates (M : Submodule ℝ (Scalar O)) (p : Plane) (ρ : ℝ) : Prop :=
  let ψ := Seed.stream (ρ/4)
  ∀ y ∈ disk p (3*ρ), ∀ z ∈ disk p (3*ρ),
    Member M (mixed (Extension.field (move ψ y)) (Extension.field (move ψ z)))

/-- A failing family supplies two actual steady velocities on that disk. -/
theorem bad_pair {p : Plane} {ρ : ℝ} (hr : 0 < ρ) (h : ¬Translates M p ρ) :
    ∃ u v, Supported (disk p (4*ρ)) u ∧ Supported (disk p (4*ρ)) v ∧
      Steady u ∧ Steady v ∧ ¬Member M (mixed u v) := by
  obtain ⟨hs,_,hi,ht⟩ := radial hr
  dsimp only [Translates] at h
  push Not at h
  obtain ⟨y,hy,z,hz,hb⟩ := h
  have hsub {x : Plane} (hx : x ∈ disk p (3*ρ)) := Disk.translated_stream (by linarith : 0 < ρ/2) (by linarith : ρ/2 < ρ)
    (show disk p (4*ρ) ⊆ disk p (4*ρ) from Subset.rfl) hs hi hx
  exact ⟨_,_,hsub hy,hsub hz,ht y,ht z,hb⟩

/-- The common counting argument for either domain. The local implication
is the mixed-translates lemma in the chosen velocity topology. -/
theorem exceptional_bound [Module.Finite ℝ (Scalar O ⧸ M)] (ho : IsOpen O)
    (hm : Interaction M) {L : Set Plane → Prop}
    (hs : ∀ p ρ, 0 < ρ → disk p (4*ρ) ⊆ O → Translates M p ρ → L (disk p (ρ-ρ/2))) :
    (exceptional O L).Finite ∧
      (exceptional O L).ncard ≤ 2 * Module.finrank ℝ (Scalar O ⧸ M) := by
  apply count
  intro ι inst hc p hp hb
  obtain ⟨ρ,hr,hsmall,hD,hd⟩ := disks ho hp (fun i => (hb i).1)
  have hh (i : ι) : ¬Translates M (p i) ρ := by
    intro ht
    apply (hb i).2
    exact ⟨ρ-ρ/2,by linarith,by linarith,(closure_disk_small
      (by linarith : 0 < ρ-ρ/2) (by linarith : ρ-ρ/2 < 4*ρ)).trans (hD i),
      hs _ _ hr (hD i) ht⟩
  choose u v hu hv hs ht he using fun i => bad_pair hr (hh i)
  have h := pair_bound hm hD hd hu hv hs ht he
  rw [hc] at h
  exact (Nat.not_succ_le_self _) h

end SingleControl.Counting
