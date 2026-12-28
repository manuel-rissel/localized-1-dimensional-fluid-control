module

public import Boundary.Layers
public import Mathlib.Tactic.Push

/-!
# Order of limits in the forced compression argument

The remaining PDE input is a local layer bound, parabolic comparison
outside that layer, and stability of the bounded-data part for small
integrated drift error. The force is fixed in physical time. No bound
uniform in the number of cycles is required.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary

open MeasureTheory Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H]

/-- Estimates for one fixed cycle count. The velocity error is err, q is
the contribution of the prescribed force, e is the drift error, g its
additive remainder, and β is the scaled reversal layer at terminal time. -/
def CompressionBounds (ν b S : ℝ) (F : ℝ → H) (err : ℝ → ℝ) : Prop :=
  ∃ (C R c M : ℝ) (σ β q : ℝ → ℝ) (e g : ℝ → ℝ → ℝ),
    0 ≤ C ∧ 0 < R ∧ 0 < c ∧
    Tendsto σ (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ => accumulated (g δ) S) (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ δ in 𝓝[>] 0, LayerEstimate S C R (σ δ) (e δ) (g δ)) ∧
    (∀ᶠ δ in 𝓝[>] 0, accumulated (e δ) S + σ δ < R →
      0 ≤ β δ ∧ β δ ≤ M * Real.exp (-c / Real.sqrt δ)) ∧
    (∀ᶠ δ in 𝓝[>] 0, 0 ≤ q δ ∧
      (q δ)^2 ≤ ν⁻¹ * ∫ t in b - δ*S..b, ‖F t‖^2) ∧
    ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
      ∀ᶠ δ in 𝓝[>] 0, accumulated (e δ) S < d →
        err δ ≤ η + C * (q δ + δ⁻¹ * β δ)

/-- Take the short-time limit after fixing the transport approximation. -/
theorem CompressionBounds.eventually_lt {ν b S T : ℝ} {F : ℝ → H} {err : ℝ → ℝ}
    (bounds : CompressionBounds ν b S F err)
    (hS : 0 ≤ S) (hb : 0 < b) (hbT : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, err δ < ε := by
  obtain ⟨C, R, c, M, σ, β, q, e, g, hC, hR, hc, hσ, hg, he, ht, hq, hsmall⟩ := bounds
  obtain ⟨hD, hB⟩ := layer_drift_and_trace hS hC hR hc hσ hg he ht
  have hQ := force_only_tends_zero hS hb hbT hF hq
  obtain ⟨d, hd, hbound⟩ := hsmall (ε / 2) (half_pos hε)
  have tend : Tendsto (fun δ => C * (q δ + δ⁻¹ * β δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hQ.add hB).const_mul C
  filter_upwards [hbound, hD.eventually (gt_mem_nhds hd),
    tend.eventually (gt_mem_nhds (half_pos hε))] with δ h hδ hu
  exact lt_of_le_of_lt (h hδ) ((add_lt_add_right hu _).trans_eq (add_halves ε))

/-- A choice of bad parameters at smaller and smaller scales would be a
single parameter path. No exchange of pointwise and uniform limits is needed. -/
theorem eventually_uniform {Q : Type*} [Nonempty Q]
    {p : ℝ → Q → Prop}
    (h : ∀ y : ℝ → Q, ∀ᶠ δ in 𝓝[>] (0:ℝ), p δ (y δ)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ y, p δ y := by
  classical
  have hex : ∀ δ : ℝ, ∃ y : Q, p δ y → ∀ z, p δ z := by
    intro δ
    by_cases hall : ∀ z, p δ z
    · exact ⟨Classical.arbitrary _, fun _ => hall⟩
    · push Not at hall
      obtain ⟨y, hy⟩ := hall
      exact ⟨y, fun hpy => (hy hpy).elim⟩
  choose y hy using hex
  exact (h y).mono (fun δ hδ => hy δ hδ)

/-- Uniform velocity error on an observation ball. The estimates may
depend on the chosen family and the fixed number of pulses. -/
theorem uniform_compression {Q : Type*} [Nonempty Q]
    {ν b S T : ℝ} {F : ℝ → H} (hS : 0 ≤ S) (hb : 0 < b) (hbT : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (y : ℝ → Q → H) (x : Q → H)
    (bounds : ∀ p : ℝ → Q, CompressionBounds ν b S F (fun δ => ‖y δ (p δ) - x (p δ)‖))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ p : Q, ‖y δ p - x p‖ < ε :=
  eventually_uniform fun p => (bounds p).eventually_lt hS hb hbT hF ε hε

end LocalizedBoundary
