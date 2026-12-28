module

public import Boundary.Compression

/-!
# From comparison on path tubes to the velocity estimate

The transport approximation and the smooth approximation of the
initial data are fixed before taking the short-time limit. A bounded
terminal scalar error is estimated on individual characteristic tubes.
For each sequence of scales it suffices to control almost every path.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary

open MeasureTheory Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H]

/-- Estimates for one compressed programme with a prescribed force.
For a smooth approximation of accuracy η the error w has a uniform
bound A and a local tube estimate. Both A and w may depend on η.
The tube constant d may also depend on the path and the accuracy ρ. -/
def TubeBounds (Ω : Set (ℝ × ℝ)) (ν b S : ℝ) (F : ℝ → H) (err : ℝ → ℝ) : Prop :=
  ∃ (C R c M : ℝ) (σ β q : ℝ → ℝ) (e g : ℝ → ℝ → ℝ),
    0 ≤ C ∧ 0 < R ∧ 0 < c ∧
    Tendsto σ (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ => accumulated (g δ) S) (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ δ in 𝓝[>] 0, LayerEstimate S C R (σ δ) (e δ) (g δ)) ∧
    (∀ᶠ δ in 𝓝[>] 0, accumulated (e δ) S + σ δ < R →
      0 ≤ β δ ∧ β δ ≤ M * Real.exp (-c / Real.sqrt δ)) ∧
    (∀ᶠ δ in 𝓝[>] 0, 0 ≤ q δ ∧
      (q δ)^2 ≤ ν⁻¹ * ∫ t in b - δ*S..b, ‖F t‖^2) ∧
    ∀ η : ℝ, 0 < η → ∃ (A : ℝ) (w : ℝ → ℝ × ℝ → ℝ),
      (∀ᶠ δ in 𝓝[>] 0, AEStronglyMeasurable (w δ) (volume.restrict Ω)) ∧
      (∀ᶠ δ in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict Ω, |w δ x| ≤ A) ∧
      (∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) →
        ∀ᵐ x ∂volume.restrict Ω, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℝ, 0 < d ∧
          ∀ᶠ n in atTop, accumulated (e (u n)) S < d →
            |w (u n) x| ≤ ρ + A * Real.exp (-d / u n)) ∧
      ∀ᶠ δ in 𝓝[>] 0, err δ ≤ η + C * (q δ + δ⁻¹ * β δ) +
        C * Real.sqrt (∫ x in Ω, (w δ x)^2)

/-- The drift bootstrap makes the tubes admissible. Dominated convergence
along arbitrary scale sequences then eliminates the bounded scalar error. -/
theorem TubeBounds.compression {Ω : Set (ℝ × ℝ)} {ν b S : ℝ}
    {F : ℝ → H} {err : ℝ → ℝ} (h : TubeBounds Ω ν b S F err)
    (hk : IsCompact (closure Ω)) (hS : 0 ≤ S) :
    CompressionBounds ν b S F err := by
  obtain ⟨C, R, c, M, σ, β, q, e, g, hC, hR, hc, hσ, hg, he, ht, hq, hdata⟩ := h
  have hE := (layer_drift_and_trace hS hC hR hc hσ hg he ht).1
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
  refine ⟨C, R, c, M, σ, β, q, e, g, hC, hR, hc, hσ, hg, he, ht, hq, ?_⟩
  intro η hη
  obtain ⟨A, w, hw, hA, htube, herr⟩ := hdata (η / 2) (half_pos hη)
  have hL : Tendsto (fun δ => ∫ x in Ω, (w δ x)^2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_iff_seq_tendsto.mpr ?_
    intro u hu
    exact bounded_scalar_recovery (w := w ∘ u) hu (hE.comp hu)
      (hu.eventually hw) (hu.eventually hA) (htube u hu)
  have hsmall := hL.sqrt.const_mul C
  rw [Real.sqrt_zero, mul_zero] at hsmall
  refine ⟨R, hR, ?_⟩
  filter_upwards [herr, hsmall.eventually (gt_mem_nhds (half_pos hη))] with δ hδ hbound
  intro _
  exact hδ.trans (by linarith)

end LocalizedBoundary
