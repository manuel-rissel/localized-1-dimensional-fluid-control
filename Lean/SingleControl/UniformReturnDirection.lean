module
public import SingleControl.UniformReturnClock
import Mathlib.Tactic.Linarith

/-! # Uniform availability and the closure under terminal jumps -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set Filter Metric
open scoped Topology
variable {X R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T a b c M ε : ℝ} {K : Set X} {z : X}

variable {P : Clock X R T} {f g : Sheet X R}

omit [NormedSpace ℝ X] in
theorem covered_of_mem (h : f ∈ P.reach a b) :
    Covered P a b K M f :=
  fun _ he => ⟨f,h,fun _ _ _ _ _ => by simpa⟩

omit [NormedSpace ℝ X] in
theorem covered_of_dense
    (h : ∀ ε : ℝ, 0 < ε → ∃ f, Covered P a b K M f ∧ Near K M ε f g) :
    Covered P a b K M g := by
  intro ε he
  obtain ⟨u,hu,ht⟩ := h _ (half_pos he)
  obtain ⟨v,hv,hv'⟩ := hu _ (half_pos he)
  refine ⟨v,hv,?_⟩
  intro α hα q x hx
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add
    (hv' α hα q x hx) (ht α hα q x hx)).trans_eq (add_halves ε))

theorem Direction.available (hz : Direction P z) : Available P z := by
  intro K hK M ε hM he
  obtain ⟨δ,hδ,hshort⟩ := P.short K hK _ (half_pos he)
  refine ⟨δ,hδ,?_⟩
  intro a b hab hd
  obtain ⟨f,hf,he'⟩ := hz hab K hK M hM (P.free hab) (ContinuousMap.id ℝ) _ (half_pos he)
  refine ⟨f,hf,?_⟩
  intro α hα q x hx
  have h := hshort a b hab hd q x hx
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add (he' α hα q x hx) ?_).trans_eq
    (add_halves ε))
  simpa using h

theorem Available.direction (hz : Available P z) : Direction P z := by
  intro a b hab K hK M hM f hf A ε he
  obtain ⟨L,hL,hcut⟩ := P.earlier hab hf K hK M hM
  obtain ⟨d,hd,hshort⟩ := P.short L hL _ (half_pos he)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (A.continuous.continuousOn (s := Icc (-M) M))
  obtain ⟨δ,hδ,hpulse⟩ := hz L hL (max C 1) _ (lt_max_of_lt_right zero_lt_one) (half_pos he)
  obtain ⟨s,hs,hsub,g,hg,hg'⟩ := hcut _ (lt_min hd hδ)
  have has : Window T a s := ⟨hab.1,hs.1,hs.2.le.trans hab.2.2⟩
  have hsb : Window T s b := ⟨hab.1.trans hs.1.le,hs.2,hab.2.2⟩
  obtain ⟨u,hu,hv⟩ := hpulse s b hsb (lt_min_iff.mp hsub).2
  refine ⟨_,P.merge has hsb hg (P.reparam hsb hu A),?_⟩
  intro α hα q x hx
  obtain ⟨hx',heq⟩ := hg' α hα q x hx
  have hA : |A α| ≤ max C 1 := (hC α (abs_le.mp hα)).trans (le_max_left _ _)
  have hi := hshort s b hsb (lt_min_iff.mp hsub).1 q _ hx'
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add (hv _ hA q _ hx') ?_).trans_eq
    (add_halves ε))
  simpa [heq,dist_comm] using hi

theorem available_iff : Available P z ↔ Direction P z :=
  ⟨Available.direction,Direction.available⟩

theorem Covered.add_direction (h : Covered P a b K M f) (hab : Window T a b)
    (hK : IsCompact K) (hM : 0 < M) (hz : Direction P z) (A : C(ℝ,ℝ)) :
    Covered P a b K M (fun α q x => f α q x + A α • z) := by
  apply covered_of_dense
  intro ε he
  obtain ⟨u,hu,hv⟩ := h ε he
  refine ⟨_,hz hab K hK M hM hu A,?_⟩
  intro α hα q x hx
  simpa using hv α hα q x hx

end SingleControl.UniformReturn
