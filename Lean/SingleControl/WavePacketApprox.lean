module
public import SingleControl.WavePacketSynthesis
public import SingleControl.WavePacketAngular

/-! # Uniform simultaneous approximation on the closed half-cylinder -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket

open Set Filter
open scoped Topology ContDiff

variable {J : Type} [Fintype J] {U K : Set ℝ} {w : J → ℝ → ℝ} {H : Ham}

theorem spectrum_approx (k : ℕ) (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    {R : ℝ} (hr : 0 < R) (hz : ∀ x D, R ≤ D → H x D = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G, Spectrum k G ∧ Close ε H G := by
  obtain ⟨F,hf,h₁⟩ := angular_approx h hp hr hz (half_pos hε)
  obtain ⟨G,hg,h₂⟩ := fourier_approx k hf (half_pos hε)
  exact ⟨G,hg,by simpa only [add_halves] using h₁.trans h₂⟩

/-- Selection precedes the choice of target or accuracy. A single term
acts on all branches and all levels. Its fast-variable jets vanish
identically off the selected class. On that class the error is uniform in
the lifted angle and on the entire closed depth half-line. -/
theorem simultaneous_approx (i₀ : J) (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ U, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) U ∨ ∀ t ∈ U, w i t ≠ w i₀ t) :
    ∃ χ : Slow U, (∀ t ∈ K, ∀ᶠ u in 𝓝 t, χ u = 1) ∧ (∀ t, χ t ∈ Icc 0 1) ∧
      ∀ H : Ham, Smooth H → Function.Periodic H (2 * Real.pi) →
      ∀ R : ℝ, 0 < R → (∀ x D, R ≤ D → H x D = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ (P : Term U) (G : Ham),
        P.degree ≤ Fintype.card J + 1 ∧ Spectrum (Fintype.card J) G ∧ Close ε H G ∧
        (∀ z t, P.eval z t = mult (selector w i₀ (offClass U w i₀) χ t z) G) ∧
        ∀ i t, (P.eval (w i t) t = if w i t = w i₀ t then mult (χ t) G else 0) ∧
          Close ε (if w i t = w i₀ t then mult (χ t) H else 0) (P.eval (w i t) t) := by
  obtain ⟨χ,hχ,hr,hsyn⟩ := simultaneous_exact i₀ hu hk hs hw hn he
  refine ⟨χ,hχ,hr,?_⟩
  intro H h hp R hR hz ε hε
  obtain ⟨G,hg,hclose⟩ := spectrum_approx (Fintype.card J) h hp hR hz hε
  obtain ⟨P,hP,hpoly,hbranch⟩ := hsyn G hg
  refine ⟨P,G,hP,hg,hclose,hpoly,fun i t => ⟨hbranch i t,?_⟩⟩
  rw [hbranch]
  split
  · exact hclose.mult (by rw [abs_of_nonneg (hr t).1]; exact (hr t).2)
  · intro i j _ x D _
    simpa using hε.le

/-- Restriction to the compact subband removes the cutoff in the conclusion. -/
theorem compact_subband (i₀ : J) (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ U, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) U ∨ ∀ t ∈ U, w i t ≠ w i₀ t)
    (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    {R : ℝ} (hr : 0 < R) (hz : ∀ x D, R ≤ D → H x D = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Term U) (G : Ham), P.degree ≤ Fintype.card J + 1 ∧ Close ε H G ∧
      ∀ i, ∀ t ∈ K, P.eval (w i t) t = if w i t = w i₀ t then G else 0 := by
  obtain ⟨χ,hχ,_,ha⟩ := simultaneous_approx i₀ hu hk hs hw hn he
  obtain ⟨P,G,hP,_,hc,_,hb⟩ := ha H h hp R hr hz ε hε
  refine ⟨P,G,hP,hc,?_⟩
  intro i t ht
  rw [(hb i t).1, (hχ t ht).self_of_nhds, show mult 1 G = G by funext x D; simp [mult]]

end SingleControl.WavePacket
