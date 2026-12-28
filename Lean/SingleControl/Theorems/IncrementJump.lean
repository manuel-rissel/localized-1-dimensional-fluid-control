module
public import SingleControl.Theorems.IncrementRuns

/-! # Adding one continuously parametrized terminal jump to a finite run -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn

variable {X R J : Type} [NormedAddCommGroup X] [TopologicalSpace J]
  {T a b c ε : ℝ} {P : Clock X R T} {K : Set X}

variable {g : Response J X R}

/-- Uniform energy approximation, with no compactness imposed on R. -/
def Attain (P : Clock X R T) (a b : ℝ) (K : Set X) (g : Response J X R) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v, Run P a b v ∧ ∀ j q, ∀ x ∈ K, dist (v j q x) (g j q x) < ε

theorem Run.attain (h : Run P a b g) : Attain P a b K g :=
  fun _ he => ⟨g,h,fun _ _ _ _ => by simpa⟩

theorem attain_of_dense
    (h : ∀ ε : ℝ, 0 < ε → ∃ f, Attain P a b K f ∧
      ∀ j q, ∀ x ∈ K, dist (f j q x) (g j q x) < ε) : Attain P a b K g := by
  intro ε he
  obtain ⟨u,hu,ht⟩ := h _ (half_pos he)
  obtain ⟨v,hv,hv'⟩ := hu _ (half_pos he)
  exact ⟨_,hv,fun j q x hx => (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hv' j q x hx) (ht j q x hx)).trans_eq (add_halves ε))⟩

variable [CompactSpace J]

theorem Attain.free (h : Attain P a b K g) (hK : IsCompact K) (hbc : Window T b c) :
    Attain P a c K (fun j q x => P.idle b c q (g j q x)) := by
  obtain ⟨u,hu,hd⟩ := h 1 zero_lt_one
  obtain ⟨D,hD,hmem,_⟩ := hu.trim hK
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn continuousOn_id
  have hbound (j : J) (q : R) (x : X) (hx : x ∈ K) : ‖g j q x‖ ≤ max (1+B) 1 := by
    refine le_trans ((norm_le_norm_sub_add _ _).trans (add_le_add ?_ (hB _ (hmem j q x hx))))
      (le_max_left _ _)
    rw [← dist_eq_norm,dist_comm]
    exact (hd j q x hx).le
  intro ε he
  obtain ⟨δ,hδ,hc⟩ := P.uniform hbc _ ε (lt_max_of_lt_right zero_lt_one) he
  obtain ⟨v,hv,hv'⟩ := h δ hδ
  refine ⟨_,hv.step hbc (P.free hbc) (0 : C(J,ℝ)),fun j q x hx => ?_⟩
  exact (dist_comm _ _).trans_lt (hc q _ _ (hbound j q x hx) ((dist_comm _ _).trans_lt
    (hv' j q x hx)))

variable [NormedSpace ℝ X] {z : X}

theorem Run.jump (h : Run P a b g) (hK : IsCompact K)
    (hz : z ∈ space P) (A : C(J,ℝ)) :
    Attain P a b K (fun j q x => g j q x + A j • z) := by
  intro ε he
  obtain ⟨L,hL,_,hcut⟩ := h.trim hK
  obtain ⟨d,hd,hshort⟩ := P.short L hL _ (half_pos he)
  obtain ⟨M,hM,hA⟩ := scalar_bound A
  obtain ⟨δ,hδ,hpulse⟩ := (mem_space.mp hz) L hL M _ hM (half_pos he)
  obtain ⟨s,hs,hsub,v,hv,hv'⟩ := hcut _ (lt_min hd hδ)
  have hsb : Window T s b := ⟨h.window.1.trans hs.1.le,hs.2,h.window.2.2⟩
  obtain ⟨u,hu,hu'⟩ := hpulse s b hsb (lt_min_iff.mp hsub).2
  refine ⟨_,hv.step hsb hu A,fun j q x hx => ?_⟩
  obtain ⟨hx',heq⟩ := hv' j q x hx
  have hi := hshort s b hsb (lt_min_iff.mp hsub).1 q _ hx'
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add (hu' _ (hA j) q _ hx') ?_).trans_eq
    (add_halves ε))
  simpa [heq,dist_comm] using hi

theorem Attain.jump (h : Attain P a b K g) (hK : IsCompact K)
    (hz : z ∈ space P) (A : C(J,ℝ)) :
    Attain P a b K (fun j q x => g j q x + A j • z) := by
  apply attain_of_dense
  intro ε he
  obtain ⟨v,hv,hv'⟩ := h ε he
  refine ⟨_,hv.jump hK hz A,fun j q x hx => ?_⟩
  simpa using hv' j q x hx

end SingleControl.Theorems.Increments
