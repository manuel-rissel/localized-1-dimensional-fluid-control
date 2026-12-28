module
public import SingleControl.WavePacketReal
public import SingleControl.WavePacketSpectrum

/-! # Exact synthesis of finite spectra

The same real expression evaluates at every weight and level, including
weights outside the interpolation list. The degree counts leaves in the
largest Lie monomial.
-/
@[expose] public noncomputable section
namespace SingleControl.WavePacket

open Set Filter
open scoped Topology ContDiff

variable {U K : Set ℝ} {k : ℕ} {G H : Ham}

theorem power_sum (k : ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.range k)
    (n : ℤ) (p : ℕ) (hp : n.natAbs + k + 1 ≤ p)
    (a : ℕ → Slow U) (ρ : Slow U) (h : ∀ r, ∀ t ∈ tsupport (a r), ρ t = 1) (A B : ℝ) :
    ∃ P : Term U, P.degree ≤ k + 1 ∧ ∀ z t x D,
      P.eval z t x D = (∑ r ∈ S, a r t * z^(r+2)) *
        ((A * Real.cos ((n:ℝ)*x) + B * Real.sin ((n:ℝ)*x)) *
          Real.exp (-((2 * (p:ℤ) + n : ℤ) : ℝ) * D)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.zero,Nat.zero_le _,fun z t x D => by simp [Term.eval]⟩
  | @insert r S hr ih =>
    obtain ⟨h₁,h₂⟩ := Finset.insert_subset_iff.mp hs
    have h₃ := Finset.mem_range.mp h₁
    obtain ⟨P,hP,eP⟩ := synthesize_power n p r (by omega) (by omega) (a r) ρ (h r) A B
    obtain ⟨Q,hQ,eQ⟩ := ih h₂
    refine ⟨.add P Q,max_le (by omega) hQ,?_⟩
    intro z t x D
    simp only [Term.eval, Pi.add_apply, eP, eQ, Finset.sum_insert hr, add_mul]

theorem Spectrum.synthesize (hg : Spectrum k G) (a : ℕ → Slow U) (ρ : Slow U)
    (h : ∀ r, ∀ t ∈ tsupport (a r), ρ t = 1) :
    ∃ P : Term U, P.degree ≤ k + 1 ∧ ∀ z t,
      P.eval z t = mult (∑ r ∈ Finset.range k, a r t * z^(r+2)) G := by
  induction hg with
  | basic n p hp A B =>
    obtain ⟨P,hP,eP⟩ := power_sum k _ (Finset.Subset.refl _) n p hp a ρ h A B
    exact ⟨P,hP,fun z t => funext fun x => funext (eP z t x)⟩
  | add _ _ ih ik =>
    obtain ⟨P,hP,eP⟩ := ih
    obtain ⟨Q,hQ,eQ⟩ := ik
    refine ⟨.add P Q,max_le hP hQ,?_⟩
    intro z t
    funext x D
    simp only [Term.eval,eP,eQ,Pi.add_apply,mult,mul_add]

theorem Close.mult {ε c : ℝ} (h : Close ε H G) (hc : |c| ≤ 1) :
    Close ε (WavePacket.mult c H) (WavePacket.mult c G) := by
  intro i j hij x D hD
  unfold WavePacket.mult
  rw [jet_scale,jet_scale,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h i j hij x D hD)

variable {J : Type} [Fintype J] {w : J → ℝ → ℝ}

/-- A single choice of the two plateaus serves all spectra. Interpolation
is exact, including at every off-class branch and outside the band. -/
theorem simultaneous_exact (i₀ : J) (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ U, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) U ∨ ∀ t ∈ U, w i t ≠ w i₀ t) :
    ∃ χ : Slow U, (∀ t ∈ K, ∀ᶠ u in 𝓝 t, χ u = 1) ∧ (∀ t, χ t ∈ Icc 0 1) ∧
      ∀ F, Spectrum (Fintype.card J) F →
        ∃ P : Term U, P.degree ≤ Fintype.card J + 1 ∧
          (∀ z t, P.eval z t = mult (selector w i₀ (offClass U w i₀) χ t z) F) ∧
          ∀ i t, P.eval (w i t) t = if w i t = w i₀ t then mult (χ t) F else 0 := by
  obtain ⟨χ,ρ,a,hχ,hr,hρ,hz,ha⟩ := smooth_selector_neighbourhood i₀ hu hk hs hw hn he
  refine ⟨χ,hχ,hr,?_⟩
  intro F hF
  obtain ⟨P,hP,eP⟩ := hF.synthesize a ρ fun r t ht => (hρ r t ht).self_of_nhds
  refine ⟨P,hP,fun z t => by rw [eP,hz],?_⟩
  intro i t
  rw [eP,ha]
  split
  · rfl
  · funext x D
    simp [mult]

end SingleControl.WavePacket
