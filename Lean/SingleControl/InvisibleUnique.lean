module
public import SingleControl.InvisibleFirst

/-! # Independence of the linearization from the outlet -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl

variable {Γ' : Set Plane} {c : Arcs Ω Γ} {d : Arcs Ω Γ'} {φ : ℝ → ℝ} {a : ℝ}

theorem expansion_ext (m : DirichletModes Ω) {X Y : Scalar Ω}
    (h : ∀ i, ⟪m.e i,X⟫_ℝ = ⟪m.e i,Y⟫_ℝ) : X = Y := by
  apply m.e.repr.injective
  ext i
  exact (m.e.repr_apply_apply X i).trans ((h i).trans (m.e.repr_apply_apply Y i).symm)

theorem same_trace (dom : Domain Ω Γ) {s t : Switched.Stream}
    (hs : s.Harmonic Ω) (ht : t.Harmonic Ω) (he : EqOn s.ψ t.ψ (frontier Ω))
    {Z W : Scalar Ω} (hz : ⇑Z =ᵐ[volume.restrict Ω] s.ψ) (hw : ⇑W =ᵐ[volume.restrict Ω] t.ψ) :
    Z = W := by
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have hg := Injection.continuous_mem dom (continuous_gradient t.smooth)
  apply expansion_ext m
  intro i
  have hi := test_harmonic_difference dom hs hz t.smooth he hw hg.coeFn_toLp m i
  rw [harmonic_gradient dom ht hg.coeFn_toLp (m.weak i).graph,inner_sub_right,
    eq_comm,mul_eq_zero] at hi
  exact (sub_eq_zero.mp (hi.resolve_left (m.pos i).ne')).symm

theorem same_harmonic (dom : Domain Ω Γ) (hl : c.L = d.L)
    (he : EqOn c.ξ d.ξ (Ioo 0 c.L)) {Z W : Scalar Ω}
    (hz : HarmonicExtension c φ Z) (hw : HarmonicExtension d φ W) : Z = W := by
  obtain ⟨s,hs,hz,hi,ho⟩ := hz
  obtain ⟨t,ht,hw,hj,hu⟩ := hw
  refine same_trace dom hs ht ?_ hz hw
  intro x hx
  by_cases h : x ∈ c.ξ '' Ioo 0 c.L
  · obtain ⟨y,hy,rfl⟩ := h
    rw [hi _ hy,he hy,hj _ (by rwa [← hl])]
  · rw [ho _ hx h,hu _ hx]
    rintro ⟨y,hy,rfl⟩
    rw [← hl] at hy
    exact h ⟨y,hy,he hy⟩

theorem unique_extension (dom : Domain Ω Γ) {Z W : Scalar Ω}
    (hz : HarmonicExtension c φ Z) (hw : HarmonicExtension c φ W) : Z = W :=
  same_harmonic dom rfl (fun _ _ => rfl) hz hw

end SingleControl.Invisible
