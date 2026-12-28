module

public import SingleControl.Theorems.RankTransportPatch

/-! # Linearised invariance and passive transport on the original quotient -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage
open Counting (vorticities)
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {e : VorticityEvolution Ω D}
  {N : Submodule ℝ (Scalar Ω)}

/-- The finite family closes under the generator modulo the original
invariant space. Thus the enlarged space is invariant for both signs of
time, without a differentiability claim for general L² representatives. -/
theorem bounded_linearized (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D)
    (he : e.Invariant E) (t : ℝ) {f : Scalar Ω} (hf : f ∈ localSpace E D) :
    e.U t f ∈ localSpace E D := by
  let N := localSpace E D
  have hN : IsClosed (N : Set (Scalar Ω)) := localSpace_closed dom hc ho hn hi hl
  have hM : vorticities E ≤ N := le_sup_left
  have hp : patchTests Ω D ≤ N := le_sup_right
  obtain ⟨F,hF,hrep⟩ := localSpace_eq dom ho hn hi hl
  have hrep' (x : Scalar Ω) (hx : x ∈ N) : ∃ a, x - F a ∈ vorticities E :=
    mem_enlarged.mp (show x ∈ enlarged (vorticities E) F by rw [← hrep]; exact hx)
  let G := fun r => N.mkQ.comp ((e.U r).toLinearMap.comp F)
  have h₀ (a : MomentVector) : G 0 a = 0 := by
    change N.mkQ (e.U 0 (F a)) = 0
    rw [e.zero]
    exact (Submodule.Quotient.mk_eq_zero N).mpr (hp (hF _))
  have hd (a : MomentVector) : ∃ b, ∀ r, HasDerivAt (fun s => G s a) (G r b) r := by
    have hΩ := patchTests_mono hi (hF a)
    have hg := N.add_mem (hp (e.localTransport _ (hF a)))
      (supported_mem hN ho hi hp (e.localCorrection _ hΩ))
    obtain ⟨b,hb⟩ := hrep' _ hg
    refine ⟨b,fun r => ?_⟩
    have hh := hM (vorticities_invariant he r hb)
    rw [map_sub] at hh
    have eq := (Submodule.Quotient.eq N).mpr hh
    change HasDerivAt (fun s => N.mkQL (e.U s (F a))) (N.mkQL (e.U r (F b))) r
    have h := N.mkQL.hasFDerivAt.comp_hasDerivAt r (linearized_derivative hΩ e r)
    exact h.congr_deriv eq
  obtain ⟨a,ha⟩ := hrep' f hf
  have ha' : e.U t (F a) ∈ N :=
    (Submodule.Quotient.mk_eq_zero N).mp (finite_motion G h₀ hd t a)
  have hh := hM (vorticities_invariant he t ha)
  rw [map_sub] at hh
  simpa only [sub_add_cancel] using N.add_mem hh ha'

/-- Duhamel in the quotient. The transported test can leave the patch,
while its correction remains in the patch at every time. -/
theorem bounded_passive (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D)
    (he : e.Invariant E) {f : ℝ → Scalar Ω} (ht : ∀ r, f r ∈ patchTests Ω Ω)
    (hv : ∀ r, HasDerivAt f (-e.transport (f r)) r)
    (hf : f 0 ∈ localSpace E D) (t : ℝ) : f t ∈ localSpace E D := by
  let N := localSpace E D
  have hN : IsClosed (N : Set (Scalar Ω)) := localSpace_closed dom hc ho hn hi hl
  have hu := fun r {x} => bounded_linearized dom hc ho hn hi hl he r (f := x)
  have hd (r : ℝ) : ∃ w ∈ N, HasDerivAt (fun s => e.U s (f s)) w r := by
    refine ⟨_,hu r (supported_mem hN ho hi le_sup_right (e.localCorrection _ (ht r))),?_⟩
    have h := moving_derivative e.U e.joint (linearized_derivative (ht r) e r) (hv r)
    rwa [map_add,map_neg,add_right_comm,add_neg_cancel,zero_add] at h
  have hg : e.U t (f t) ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).mp
    exact (constant_class hN hd t).trans ((Submodule.Quotient.mk_eq_zero N).mpr
      (by rw [e.zero]; exact hf))
  have h := hu (-t) hg
  rwa [← e.add,neg_add_cancel,e.zero] at h

end SingleControl.Theorems.RankTransport
