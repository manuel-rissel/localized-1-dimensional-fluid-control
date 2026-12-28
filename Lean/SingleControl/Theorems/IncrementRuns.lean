module
public import SingleControl.UniformReturnSpace

/-! # Finite runs with independent, continuously varying amplitudes

The same uncertain physical data are kept for all pieces. Compactness
of the terminal velocities follows by shortening the final free tail.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Increments
open Set SingleControl.UniformReturn

variable {X R J : Type} [NormedAddCommGroup X] [TopologicalSpace J]
  {T a b c ε : ℝ} {P : Clock X R T} {K : Set X}

abbrev Response (J X R : Type) := J → R → X → X

/-- A finite concatenation. At each step the scalar control may depend
on a different continuous real function of the common parameter. -/
inductive Run (P : Clock X R T) : ℝ → ℝ → Response J X R → Prop
  | one {a b : ℝ} (hab : Window T a b) {f : Sheet X R}
      (hf : f ∈ P.reach a b) (A : C(J,ℝ)) : Run P a b (fun j => f (A j))
  | step {a b c : ℝ} {g : Response J X R} (hg : Run P a b g)
      (hbc : Window T b c) {f : Sheet X R} (hf : f ∈ P.reach b c)
      (A : C(J,ℝ)) : Run P a c (fun j q x => f (A j) q (g j q x))

variable {g : Response J X R}

theorem Run.window (h : Run P a b g) : Window T a b := by
  induction h with
  | one hab _ _ => exact hab
  | step _ hbc _ _ ih => exact ⟨ih.1,ih.2.1.trans hbc.2.1,hbc.2.2⟩

variable [CompactSpace J]

theorem scalar_bound (A : C(J,ℝ)) : ∃ M : ℝ, 0 < M ∧ ∀ j, |A j| ≤ M := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn A.continuous.continuousOn
  exact ⟨max B 1,lt_max_of_lt_right zero_lt_one,fun j => (hB j (mem_univ j)).trans (le_max_left _ _)⟩

omit [CompactSpace J] in
theorem trim_of_cuts (h : Run P a b g) (ht : ∃ D : Set X, IsCompact D ∧
      ∀ δ : ℝ, 0 < δ → ∃ s ∈ Ioo a b, b - s < δ ∧
      ∃ v : Response J X R, Run P a s v ∧ ∀ j q, ∀ x ∈ K, v j q x ∈ D ∧
        g j q x = P.idle s b q (v j q x)) :
    ∃ D : Set X, IsCompact D ∧ (∀ j q, ∀ x ∈ K, g j q x ∈ D) ∧
      ∀ δ : ℝ, 0 < δ → ∃ s ∈ Ioo a b, b - s < δ ∧
      ∃ v : Response J X R, Run P a s v ∧ ∀ j q, ∀ x ∈ K, v j q x ∈ D ∧
        g j q x = P.idle s b q (v j q x) := by
  obtain ⟨D,hD,hc⟩ := ht
  refine ⟨D,hD,?_,hc⟩
  intro j q x hx
  rw [← hD.isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hshort⟩ := P.short D hD ε hε
  obtain ⟨s,hs,hd,v,_,hv⟩ := hc δ hδ
  obtain ⟨hy,he⟩ := hv j q x hx
  rw [he]
  exact ⟨_,hy,hshort s b ⟨h.window.1.trans hs.1.le,hs.2,h.window.2.2⟩ hd q _ hy⟩

/-- One compact set suffices for every truncated endpoint and the
untruncated endpoint, even when the data index has no topology. -/
theorem Run.trim (h : Run P a b g) (hK : IsCompact K) :
    ∃ D : Set X, IsCompact D ∧ (∀ j q, ∀ x ∈ K, g j q x ∈ D) ∧
      ∀ δ : ℝ, 0 < δ → ∃ s ∈ Ioo a b, b - s < δ ∧
      ∃ v : Response J X R, Run P a s v ∧ ∀ j q, ∀ x ∈ K, v j q x ∈ D ∧
        g j q x = P.idle s b q (v j q x) := by
  induction h with
  | one hab hf A =>
    obtain ⟨M,hM,ha⟩ := scalar_bound A
    obtain ⟨D,hD,hc⟩ := P.earlier hab hf K hK M hM
    apply trim_of_cuts (Run.one hab hf A)
    refine ⟨D,hD,fun δ hδ => ?_⟩
    obtain ⟨s,hs,hd,v,hv,he⟩ := hc δ hδ
    exact ⟨s,hs,hd,_,.one ⟨hab.1,hs.1,hs.2.le.trans hab.2.2⟩ hv A,
      fun j => he _ (ha j)⟩
  | step hu hbc hf A ih =>
    obtain ⟨D,hD,he,_⟩ := ih
    obtain ⟨M,hM,ha⟩ := scalar_bound A
    obtain ⟨L,hL,hc⟩ := P.earlier hbc hf D hD M hM
    apply trim_of_cuts (Run.step hu hbc hf A)
    refine ⟨L,hL,fun δ hδ => ?_⟩
    obtain ⟨s,hs,ht,v,hv,hy⟩ := hc δ hδ
    exact ⟨s,⟨hu.window.2.1.trans hs.1,hs.2⟩,ht,_,
      .step hu ⟨hbc.1,hs.1,hs.2.le.trans hbc.2.2⟩ hv A,
      fun j q x hx => hy _ (ha j) q _ (he j q x hx)⟩

end SingleControl.Theorems.Increments
