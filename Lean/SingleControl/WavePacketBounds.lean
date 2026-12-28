module
public import SingleControl.WavePacketLie
public import SingleControl.WavePacketApprox
public import SingleControl.WavePacketShrink

/-! # One common polynomial with uniform Hamiltonian and field bounds

The weights are smooth on the open band. The nonvanishing and tie tests
are imposed only on the compact set where the approximation is requested.
-/
@[expose] public noncomputable section
namespace SingleControl.WavePacket

open Set
open scoped ContDiff

variable {J : Type} [Fintype J] {U K : Set ℝ} {w : J → ℝ → ℝ} {H G : Ham}

/-- Realize a prescribed spectrum on the entire tied class using the
original open band for all the elementary amplitudes. -/
theorem Spectrum.on_compact_weights (hg : Spectrum (Fintype.card J) G)
    (i₀ : J) (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ K, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) K ∨ ∀ t ∈ K, w i t ≠ w i₀ t) :
    ∃ P : Term U, P.degree ≤ Fintype.card J + 1 ∧
      ∀ i, ∀ t ∈ K, P.eval (w i t) t = if w i t = w i₀ t then G else 0 := by
  obtain ⟨V,v,hV,hKV,hVU,hv,hvs,hvn,hve⟩ := extend_ties i₀ hu hs hw hn he
  obtain ⟨χ,ρ,a,hχ,_,hρ,ha⟩ := smooth_selector i₀ hV hk hKV hvs hvn hve
  let widen (b : Slow V) : Slow U := ⟨b.toFun,b.smooth,b.compact,b.inside.trans hVU⟩
  obtain ⟨P,hP,eP⟩ := hg.synthesize (fun r => widen (a r)) (widen ρ) hρ
  refine ⟨P,hP,fun i t ht => ?_⟩
  rw [← hv i ht,← hv i₀ ht,eP]
  change mult (∑ r ∈ Finset.range (Fintype.card J), a r t * v i t ^ (r+2)) G = _
  rw [ha,hχ t ht]
  split <;> funext x D <;> simp [mult]

/-- The polynomial is independent of both the branch index and the
observation point. The fast-variable derivative estimate uses operator
norm on the lifted plane. The vanishing off the tied class is exact. -/
theorem common_polynomial (i₀ : J) (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hn : ∀ t ∈ K, w i₀ t ≠ 0)
    (he : ∀ i, EqOn (w i) (w i₀) K ∨ ∀ t ∈ K, w i t ≠ w i₀ t)
    (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    {R : ℝ} (hr : 0 < R) (hz : ∀ x D, R ≤ D → H x D = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Term U) (G : Ham), Spectrum (Fintype.card J) G ∧ Close ε H G ∧
      P.degree ≤ Fintype.card J + 1 ∧ ∀ i, ∀ t ∈ K,
        P.eval (w i t) t = (if w i t = w i₀ t then G else 0) ∧
        ∀ x : ℝ × ℝ, 0 ≤ x.2 →
          ‖P.evalField (w i t) t x - (if w i t = w i₀ t then field H else 0) x‖ ≤ ε ∧
          ‖fderiv ℝ (P.evalField (w i t) t) x -
            fderiv ℝ (if w i t = w i₀ t then field H else 0) x‖ ≤ ε := by
  obtain ⟨G,hG,hclose⟩ := spectrum_approx (Fintype.card J) h hp hr hz (half_pos hε)
  obtain ⟨P,hP,eP⟩ := hG.on_compact_weights i₀ hu hk hs hw hn he
  have hhalf := half_le_self hε.le
  refine ⟨P,G,hG,fun i j hij x D hd => (hclose i j hij x D hd).trans hhalf,
    hP,fun i t ht => ⟨eP i t ht,fun x hx => ?_⟩⟩
  rw [P.evalField_eq,eP i t ht]
  by_cases hi : w i t = w i₀ t
  · simp only [ite_eq_left hi]
    rw [norm_sub_rev, norm_sub_rev (fderiv ℝ (field G) x)]
    exact ⟨(hclose.field_bound hx).trans hhalf,
      (hclose.field_deriv_bound h hG.smooth hx).trans_eq (mul_div_cancel₀ ε two_ne_zero)⟩
  · simp [hi,field_zero,hε.le]

end SingleControl.WavePacket
