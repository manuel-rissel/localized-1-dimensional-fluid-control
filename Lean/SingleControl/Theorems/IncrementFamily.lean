module
public import SingleControl.Theorems.IncrementNet

/-! # A continuously varying increment, independently of the uncertain data -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn

variable {X R J : Type} [NormedAddCommGroup X] [TopologicalSpace J]
  {T a b c ε : ℝ} {P : Clock X R T} {K : Set X}

variable [NormedSpace ℝ X] [CompactSpace J] {g : Response J X R}

theorem Attain.sum (h : Attain P a b K g) (hK : IsCompact K)
    {ι : Type} (s : Finset ι) (z : ι → X) (hz : ∀ i ∈ s, z i ∈ space P)
    (A : ι → C(J,ℝ)) :
    Attain P a b K (fun j q x => g j q x + ∑ i ∈ s, A i j • z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    have ht := (ih (fun k hk => hz k (Finset.mem_insert_of_mem hk))).jump
      hK (hz i (Finset.mem_insert_self _ _)) (A i)
    simp only [Finset.sum_insert hi,← add_assoc]
    simpa only [add_right_comm] using ht

theorem Attain.family (h : Attain P a b K g) (hK : IsCompact K)
    (Z : C(J,X)) (hz : ∀ j, Z j ∈ space P) :
    Attain P a b K (fun j q x => g j q x + Z j) := by
  apply attain_of_dense
  intro ε he
  obtain ⟨s,A,hs,ha⟩ := finite_net Z he
  have hm (z : X) (h : z ∈ s) : z ∈ space P := by
    obtain ⟨j,rfl⟩ := hs z h
    exact hz j
  refine ⟨_,h.sum hK s id hm A,fun j q x hx => ?_⟩
  simpa using ha j

/-- A fixed finite series of jumps, with arbitrary positive gaps.
At each later time the common parameter can select a different increment. -/
inductive Schedule (P : Clock X R T) (a : ℝ) : ℝ → Response J X R → Prop
  | start {b : ℝ} (hab : Window T a b) :
      Schedule P a b (fun _ => P.idle a b)
  | advance {b c : ℝ} {f : Response J X R} (h : Schedule P a b f)
      (hbc : Window T b c) : Schedule P a c (fun j q x => P.idle b c q (f j q x))
  | add {b : ℝ} {f : Response J X R} (h : Schedule P a b f)
      (Z : C(J,X)) (hz : ∀ j, Z j ∈ space P) :
      Schedule P a b (fun j q x => f j q x + Z j)

theorem Schedule.attain (h : Schedule P a b g) (hK : IsCompact K) :
    Attain P a b K g := by
  induction h with
  | start hab => exact (Run.one hab (P.free hab) (0 : C(J,ℝ))).attain
  | advance _ hbc ih => exact ih.free hK hbc
  | add _ Z hz ih => exact ih.family hK Z hz

theorem translation (P : Clock X R T) (hK : IsCompact K)
    (Z : C(J,X)) (hz : ∀ j, Z j ∈ space P) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, Window T a b → b-a < δ →
      ∃ f, Run P a b f ∧ ∀ j q, ∀ x ∈ K, dist (f j q x) (x + Z j) < ε := by
  obtain ⟨δ,hδ,hshort⟩ := P.short K hK _ (half_pos he)
  refine ⟨δ,hδ,fun a b hab hd => ?_⟩
  obtain ⟨f,hf,ht⟩ := ((Schedule.start hab).add Z hz).attain hK _ (half_pos he)
  refine ⟨f,hf,fun j q x hx => ?_⟩
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add (ht j q x hx) ?_).trans_eq
    (add_halves ε))
  simpa using hshort a b hab hd q x hx

end SingleControl.Theorems.Increments
