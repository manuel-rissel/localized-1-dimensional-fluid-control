module
public import SingleControl.Outward
import Mathlib.Tactic.Positivity

/-! # Rearrangement in vorticity by signed harmonic motions and one short cut -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Bracket SingleControl.Chart SingleControl.Hamilton
open scoped Topology

variable {Ω Γ E : Set Plane} {X : Plane → Plane} {A : ℝ}
    (g : Switched.Generator X A) {f : Plane → Plane}

def safe (Ω E : Set Plane) := (frontier Ω ∩ closure E)ᶜ

theorem safe_open (Ω E : Set Plane) : IsOpen (safe Ω E) :=
  (isClosed_frontier.inter isClosed_closure).isOpen_compl

theorem safe_disjoint (Ω E : Set Plane) : Disjoint (safe Ω E) (frontier Ω ∩ E) :=
  disjoint_left.mpr fun _ h k => h ⟨k.1,subset_closure k.2⟩

def update (dom : Domain Ω Γ) {L : ℝ} (hL : 0 ≤ L) {v : Plane → Plane}
    (hv : Word g Ω E (safe Ω E) L v) : Passage Ω :=
  cutWord g dom (safe_open Ω E) (safe_disjoint Ω E) hL hv

/-- The cut length may be chosen below an arbitrary positive tolerance.
The word and the cut are common to the entire compact family. -/
theorem ideal_update (dom : Domain Ω Γ) (ho : IsOpen E) (ha : (frontier Ω ∩ E).Nonempty)
    (hX : ∀ x ∈ frontier Ω ∩ closure E, Outward Ω X x) (hf : Allowed Ω f)
    {C : Set (Vorticity Ω)} (hc : IsCompact C) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ L, ∃ hL : 0 < L, L < δ ∧
      ∃ v, ∃ hv : Word g Ω E (safe Ω E) L v, ∀ u ∈ C,
        ‖(update g dom hL.le hv).operator dom.isOpen u - Grid.pull (hf.area dom) u‖ < ε := by
  have hi : Ω ⊆ safe Ω E := fun x hx h => h.1.2 (dom.isOpen.interior_eq.symm ▸ hx)
  let l := fun n : ℕ => 1 / ((n:ℝ)+1)
  have ht : Tendsto l atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < l n := by unfold l; positivity
  obtain ⟨n,hn,hcut⟩ := ((ht.eventually (gt_mem_nhds hd)).and
    (vanishing g dom hf (fun n => (hp n).le) ht hc (half_pos he))).exists
  obtain ⟨v,hv,hword⟩ := word_limit g dom ho ha (safe_open Ω E) hi
    (safe_disjoint Ω E) hf (hp n).le (clearance g (hp n) hX) hc (half_pos he)
  refine ⟨l n,hp n,hn,v,hv,fun u hu => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hword u hu) (hcut u hu)).trans_eq (add_halves ε))

end SingleControl.Cut
