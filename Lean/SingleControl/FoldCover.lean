module
public import SingleControl.FoldCoverInlet
import Mathlib.Tactic.Ring

/-! # The closed copies of the common room cover the fluid -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

variable {Q : Placement F}

/-- An interface point inside the fluid has a companion on the physical
boundary. No signed evaluation there can be nonzero on the probe family. -/
theorem outer_zero (r : Room Q)
    (h : ∀ j (q : Test F) x, x ∈ r.D → q.U.ψ ((Q.S j).act x) = F.e j * q.U.ψ x)
    {x : Plane} (hx : x ∈ frontier r.D) (i : ι) (hi : (Q.S i).act x ∈ Ω) :
    ∀ q : Test F, q.U.ψ ((Q.S i).act x) = 0 := by
  obtain ⟨j,hj⟩ := r.outer x hx
  have he : F.e i * F.e j = 1 ∨ F.e i * F.e j = -1 := by
    rcases F.orient i with a|a <;> rcases F.orient j with b|b <;> simp [a,b]
  refine no_evaluation F hi hj he (fun q => ?_)
  have hw (k : ι) : q.U.ψ ((Q.S k).act x) = F.e k * q.U.ψ x := by
    have heq : EqOn (q.U.ψ ∘ (Q.S k).act) (fun y => F.e k * q.U.ψ y) r.D :=
      fun y hy => h k q y hy
    exact heq.closure (q.U.smooth.continuous.comp (Q.S k).cont)
      (continuous_const.mul q.U.smooth.continuous) hx.1
  rw [hw i,hw j]
  rcases F.orient j with h'|h' <;> rw [h'] <;> ring

theorem cover (r : Room Q)
    (h : ∀ j (q : Test F) x, x ∈ r.D → q.U.ψ ((Q.S j).act x) = F.e j * q.U.ψ x) :
    Ω ⊆ ⋃ j, (Q.S j).act '' closure r.D := by
  let K := ⋃ j, (Q.S j).act '' closure r.D
  have hk : IsClosed K := isClosed_iUnion_of_finite fun j =>
    (Q.S j).homeo.isClosed_image.mpr isClosed_closure
  have hb : ∀ x ∈ frontier K, x ∈ Ω → ∀ q : Test F, q.U.ψ x = 0 := by
    intro x hx
    have hmem : x ∈ K := hk.closure_eq ▸ hx.1
    obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hmem
    have hfront : y ∈ frontier r.D := by
      refine ⟨hy,fun hi => hx.2 ?_⟩
      have ho : IsOpen ((Q.S j).act '' r.D) := (Q.S j).homeo.isOpen_image.mpr r.openD
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset (ho.mem_nhds (mem_image_of_mem _ (interior_subset hi))) ?_
      exact (image_mono subset_closure).trans (subset_iUnion (fun i => (Q.S i).act '' closure r.D) j)
    exact outer_zero r h hfront j
  refine dense_cover F hk (fun j s hs => inlet_filled F hk hb j hs ?_) hb
  rw [← Q.point j s hs]
  have hm : MapsTo (Q.S j).act r.D (Ω ∩ K) := fun _ hy =>
    ⟨r.maps j hy,mem_iUnion.mpr ⟨j,mem_image_of_mem _ (subset_closure hy)⟩⟩
  exact hm.closure (Q.S j).cont (r.attached s hs)

end SingleControl.Fold
