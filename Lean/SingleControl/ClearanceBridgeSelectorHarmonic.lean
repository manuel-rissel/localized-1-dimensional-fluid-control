module
public import SingleControl.ClearanceBridgeSelectorData

/-! # Uniform gradient control by the ambient boundary jets -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.SignedRealization (Law)
open SingleControl.Cone.Rough Planar.ArcControl Metric

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}
  {dom : Domain Ω Γ} {Y : H Ω} {A : Type} [TopologicalSpace A]
  {D : Set (A × Plane)} {W U : A → Plane → Plane} {l v : A → Cut.Passage Ω}
  {S : A → ℝ} {ε δ t T : ℝ}

variable {g k : Leg dom p Y I} {F : A → Leg dom p Y I} {i j : A} {x y : Plane}


/-- Subtract an explicit, possibly nonharmonic, extension before applying
the boundary estimate. The constant depends only on the domain. -/
theorem harmonic_difference (dom : Domain Ω Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : Switched.Stream) (f g : Plane → ℝ),
      s.Harmonic Ω → t.Harmonic Ω →
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      EqOn s.ψ f (frontier Ω) → EqOn t.ψ g (frontier Ω) →
      ∀ ε : ℝ, 0 ≤ ε →
      (∀ x ∈ closure Ω, |planarLap f x - planarLap g x| ≤ ε) →
      (∀ x ∈ closure Ω, ‖gradient f x - gradient g x‖ ≤ ε) →
      ∀ x ∈ closure Ω, ‖gradient s.ψ x - gradient t.ψ x‖ ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := dom.layer_gradient
  refine ⟨C+1,by positivity,?_⟩
  intro s t f g hs ht hf hg he he' ε hε hl hb x hx
  let u := (s.ψ-t.ψ) - (f-g)
  have hs' : ContDiff ℝ ∞ (s.ψ-t.ψ) := s.smooth.sub t.smooth
  have hf' : ContDiff ℝ ∞ (f-g) := hf.sub hg
  have hu : ContDiff ℝ ∞ u := hs'.sub hf'
  have hw (y) (hy : y ∈ frontier Ω) : u y = 0 := by
    simp only [u,Pi.sub_apply,he hy,he' hy,sub_self]
  have hl' (y) (hy : y ∈ Ω) : |planarLap u y| ≤ ε := by
    have h₁ : planarLap s.ψ y = 0 := hs y hy
    have h₂ : planarLap t.ψ y = 0 := ht y hy
    unfold u
    rw [lap_sub hs' hf',lap_sub s.smooth t.smooth,lap_sub hf hg,h₁,h₂,sub_self,zero_sub,
      abs_neg]
    exact hl y (subset_closure hy)
  have hh := h 0 ε ε le_rfl hε hε u hu hw hl' (fun y hy _ => hl' y hy)
  have hh' : ‖gradient u x‖ ≤ C*(ε*0+ε) :=
    le_on_closure hh (continuous_gradient hu).norm.continuousOn continuous_const.continuousOn hx
  unfold u at hh'
  rw [gradient_sub hs' hf',gradient_sub s.smooth t.smooth,gradient_sub hf hg,
    mul_zero,zero_add] at hh'
  rw [add_mul,one_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hh' (hb x hx))

variable {B : Type} [NormedAddCommGroup B] {b : A → Plane → B}

theorem nearby_extension (dom : Domain Ω Γ)
    (hb : Continuous (fun q : A × Plane => b q.1 q.2))
    (i : A) (hε : 0 < ε) :
    ∀ᶠ j in 𝓝 i, ∀ x ∈ closure Ω, ‖b j x - b i x‖ ≤ ε := by
  have hd : Continuous (fun q : A × Plane => b q.1 q.2 - b i q.2) :=
    hb.sub (hb.comp (continuous_const.prodMk continuous_snd))
  have hi : ({i} : Set A) ×ˢ closure Ω ⊆ {q : A × Plane | ‖b q.1 q.2 - b i q.2‖ < ε} := by
    rintro ⟨_,x⟩ ⟨rfl,_⟩
    simpa using hε
  obtain ⟨U,W,hU,_,hu,hw,huw⟩ := generalized_tube_lemma isCompact_singleton
    dom.bounded.isCompact_closure (isOpen_lt hd.norm continuous_const) hi
  filter_upwards [hU.mem_nhds (hu (mem_singleton i))] with j hj x hx
  exact le_of_lt (@huw (j,x) ⟨hj,hw hx⟩)

end SingleControl.ClearanceBridge.Vary
