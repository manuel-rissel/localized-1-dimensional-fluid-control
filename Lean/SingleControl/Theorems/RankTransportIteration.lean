module

public import SingleControl.Theorems.RankTransportSupport
public import SingleControl.Theorems.RankTransportBounded

/-! # The short-time support argument and its iteration

A single neighborhood of zero works for a finite family of patch
representatives. The supported L² classes belong to the closed patch
space by density, which suffices for iteration.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage
open Counting (vorticities)
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {e : VorticityEvolution Ω D}
  {N : Submodule ℝ (Scalar Ω)}

open Planar.Interior.Transport (Solution solution constantRule linearized linearized_curl)

theorem short_invariance (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D)
    {u : tests dom D} (a : Solution u) (he : a.m.ev.Invariant E) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ f ∈ localSpace E D, a.m.ev.U t f ∈ localSpace E D := by
  obtain ⟨F,hF,hrep⟩ := localSpace_eq dom ho hn hi hl
  let b := Module.finBasis ℝ MomentVector
  let N := localSpace E D
  have hN : IsClosed (N : Set (Scalar Ω)) := localSpace_closed dom hc ho hn hi hl
  have hM : vorticities E ≤ N := le_sup_left
  have hp : patchTests Ω D ≤ N := le_sup_right
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, a.m.ev.U t (F (b i)) ∈ N := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [small_time_support a ho (hF (b i))] with t ht
    obtain ⟨B,_,hB,h⟩ := ht
    apply supported_mem hN ho hi hp
    filter_upwards [h] with x hx hn using hx fun he => hn (hB he)
  filter_upwards [hall] with t ht
  have hfamily (x : MomentVector) : a.m.ev.U t (F x) ∈ N := by
    rw [← b.sum_repr x,map_sum,map_sum]
    apply N.sum_mem
    intro i _
    rw [map_smul,map_smul]
    exact N.smul_mem _ (ht i)
  intro f hf
  rw [hrep] at hf
  obtain ⟨x,hx⟩ := mem_enlarged.mp hf
  have h := hM (vorticities_invariant he t hx)
  rw [map_sub] at h
  simpa only [sub_add_cancel] using N.add_mem h (hfamily x)

theorem iterate_steps (h : ∀ᶠ t : ℝ in 𝓝 0, ∀ f ∈ N, e.U t f ∈ N)
    (t : ℝ) (f : Scalar Ω) (hf : f ∈ N) : e.U t f ∈ N := by
  obtain ⟨n,hn,hstep⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat t).eventually h)).exists
  have hs (k : ℕ) : e.U ((k:ℝ)*(t/n)) f ∈ N := by
    induction k with
    | zero => simpa only [Nat.cast_zero,zero_mul,e.zero] using hf
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm,e.add]
      exact hstep _ ih
  have hne : (n:ℝ) ≠ 0 := by positivity
  simpa only [mul_div_cancel₀ _ hne] using hs n

/-- The stationary return supplies invariance of M. Iterating the
support argument in the enlarged space gives equality at every time. -/
theorem stationary_invariant (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D)
    (hR : Returns.Stable (constantRule dom) E)
    (u : tests dom D) (hu : u.val ∈ E) (hb : Tests.B u u ∈ E)
    (t : ℝ) (f : Scalar Ω) :
    (solution u).m.ev.U t f ∈ localSpace E D ↔ f ∈ localSpace E D := by
  have he : (solution u).m.ev.Invariant E := by
    intro r v hv
    exact ⟨linearized u r v,hR _ _ _ _ ⟨D,u,r,rfl,rfl,rfl,rfl⟩ hu hu hb v hv,
      (linearized_curl u r v).symm⟩
  have h := short_invariance hc ho hn hi hl (solution u) he
  refine ⟨fun hf => ?_,iterate_steps h t f⟩
  have ht := iterate_steps h (-t) _ hf
  rwa [← (solution u).m.ev.add,neg_add_cancel,(solution u).m.ev.zero] at ht

end SingleControl.Theorems.RankTransport
