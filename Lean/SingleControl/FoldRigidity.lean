module
public import SingleControl.FoldStream
public import SingleControl.FoldSum
public import SingleControl.FoldBoundary
public import SingleControl.FoldCover
public import SingleControl.FoldMirror
public import SingleControl.Pole
public import SingleControl.Tied
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global rigidity of a tied family and the reflection criterion -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}


/-- A common zero gives a cancelling Green sum. Its singularity forces
an opposite orientation with exactly the same physical image. -/
theorem Room.pair {Q : Placement F} (r : Room Q) :
    ∀ x ∈ frontier r.D, ∀ i, (Q.S i).act x ∈ Ω →
      ∃ j, F.e j ≠ F.e i ∧ (Q.S j).act x = (Q.S i).act x := by
  intro x hx i hi
  obtain ⟨G,hG⟩ := Pole.exists_green dom hi
  have hz := outer_zero r r.copies hx i hi
  exact coincident r hG (r.green_sum hG hi hz) hx.1 i rfl

/-- The common component covers the whole domain after we rule out
two arcs of equal orientation by approaching an inlet endpoint. -/
theorem rigidity [Nontrivial ι] (F : Family dom p ι) : F.RigidConclusion := by
  obtain ⟨Q⟩ := place F
  obtain ⟨r⟩ := Q.room
  obtain ⟨C,hC⟩ := r.stream
  have hi := boundary_injective r C hC (r.stream_arc hC) (cover r r.copies) r.pair
  obtain ⟨hc,ho⟩ := ends_pair F hi
  have he := r.exhaust hi r.pair
  obtain ⟨j,hj⟩ := exists_ne F.base
  have hm : MapsTo (Q.S j).act Ω Ω := fun _ hx => r.maps j (he.symm.subset hx)
  obtain ⟨S,hS⟩ := as_mirror (Q.S j) dom ((Q.sign j).trans (ho j hj)) hm
  refine ⟨hc,S,mirror_geometric dom p S (C j) (hS.symm ▸ hm) ?_,?_⟩
  · intro x hx
    rw [hS, hC j x (he.symm.subset hx), ho j hj, neg_one_mul]
  · intro k hk
    have hkj : k = j := hi ((ho k hk).trans (ho j hj).symm)
    subst k
    exact ⟨ho j hj,fun s hs => by rw [hS,Q.point j s hs]⟩

end SingleControl.Fold

namespace SingleControl.Reflection
open Set LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}

/-- Local saturation for any signed trace satisfying the overlap condition
in the absence of an obstructing reflection. -/
theorem saturation_of_noReflection (dom : Domain Ω Γ)
    (hφ : Inlet.Trace c φ) (ho : Inlet.Overlap p φ) (hn : NoReflection p φ) :
    LocalSaturation dom p φ :=
  Tied.saturation dom (fun _ _ _ F => Fold.rigidity F) hφ ho hn

/-- All four statements are equivalent for the same domain, densities and trace. -/
theorem reflection_criterion (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) (ho : Inlet.Overlap p φ) :
    (NoReflection p φ ↔ LocalSaturation dom p φ) ∧
    (NoReflection p φ ↔ Steering p φ) ∧ (NoReflection p φ ↔ FromRest dom p φ) :=
  Tied.equivalences_of_rigidity dom (fun _ _ _ F => Fold.rigidity F) hφ ho

end SingleControl.Reflection

