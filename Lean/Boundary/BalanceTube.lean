module

public import Boundary.BalanceEquation

/-!
# The comparison argument with a common drift

The full zero-trace scalar and the force response solve the same
time-dependent equation. The comparison data require neither a tested
balance nor an a priori fourth-power estimate.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary

open MeasureTheory Set Filter Spatial
open scoped Topology

variable {Ω : Set Plane} {ν b S T : ℝ} {F : ℝ → H Ω}

/-- The response defining q has zero initial data. It shares the drift D
and the physical forcing F with the scalar z controlling the residual. -/
def WeakEnergyData (Ω : Set Plane) (ν b S : ℝ) (F : ℝ → H Ω)
    (q : ℝ → ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ (C c M B : ℝ) (z : ℝ → ℝ → Scalar Ω), 0 ≤ C ∧ 0 < c ∧ 0 ≤ B ∧
    (∀ᶠ δ in 𝓝[>] 0, ∃ D G v V,
      WeakDirichlet ν b S δ F D (z δ) G ∧ ‖z δ 0‖^2 ≤ B ∧
      WeakDirichlet ν b S δ F D v V ∧ v 0 = 0 ∧ q δ = ‖v S‖) ∧
    (∀ᶠ δ in 𝓝[>] 0, ∀ᵐ s ∂volume.restrict (Icc 0 S),
      g δ s ≤ C * (δ * (1 + scalarFour (z δ s))) + M * Real.exp (-c / Real.sqrt δ))

theorem WeakEnergyData.energy {q : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (h : WeakEnergyData Ω ν b S F q g) (hS : 0 ≤ S) (hb : 0 < b) (hbT : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) :
    EnergyData Ω ν b S F q g := by
  obtain ⟨C,c,M,B,z,hC,hc,hB,he,hg⟩ := h
  have ht : Tendsto (fun δ : ℝ => b - δ*S) (𝓝[>] 0) (𝓝 b) := by
    have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul, sub_zero] using (h0.mul_const S).const_sub b
  have hf : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S)) := by
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    filter_upwards [hp, ht.eventually (lt_mem_nhds hb)] with δ hδ hstart
    exact fastTime_memLp hδ hS hstart.le hbT hF
  refine ⟨C,c,M,B,z,hC,hc,hB,?_,hg,?_⟩
  · filter_upwards [he,hf] with δ hd hforce
    obtain ⟨D,G,v,V,hz,hinit,_⟩ := hd
    exact ⟨G, (hz.parabolic hforce).energy, hinit⟩
  · filter_upwards [he,hf] with δ hd hforce
    obtain ⟨D,G,v,V,_,_,hv,hinit,hq⟩ := hd
    exact ⟨v,V,(hv.parabolic hforce).energy,hinit,hq⟩

/-- Path comparison with the two weak Dirichlet equations as input. -/
def WeakTubeBounds (Ω : Set (ℝ × ℝ)) (ν b S : ℝ) (F : ℝ → H Ω) (err : ℝ → ℝ) : Prop :=
  ∃ (C R c M : ℝ) (β q : ℝ → ℝ) (e g : ℝ → ℝ → ℝ),
    0 ≤ C ∧ 0 < R ∧ 0 < c ∧
    WeakEnergyData Ω ν b S F q g ∧
    (∀ᶠ δ in 𝓝[>] 0, LayerEstimate S C R (fourthRoot δ) (e δ) (g δ)) ∧
    (∀ᶠ δ in 𝓝[>] 0, accumulated (e δ) S + fourthRoot δ < R →
      0 ≤ β δ ∧ β δ ≤ M * Real.exp (-c / Real.sqrt δ)) ∧
    ∀ η : ℝ, 0 < η → ∃ (A : ℝ) (w : ℝ → ℝ × ℝ → ℝ),
      (∀ᶠ δ in 𝓝[>] 0, AEStronglyMeasurable (w δ) (volume.restrict Ω)) ∧
      (∀ᶠ δ in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict Ω, |w δ x| ≤ A) ∧
      (∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) →
        ∀ᵐ x ∂volume.restrict Ω, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℝ, 0 < d ∧
          ∀ᶠ n in atTop, accumulated (e (u n)) S < d →
            |w (u n) x| ≤ ρ + A * Real.exp (-d / u n)) ∧
      ∀ᶠ δ in 𝓝[>] 0, err δ ≤ η + C * (q δ + δ⁻¹ * β δ) +
        C * Real.sqrt (∫ x in Ω, (w δ x)^2)

theorem WeakTubeBounds.energy {err : ℝ → ℝ} (h : WeakTubeBounds Ω ν b S F err)
    (_hν : 0 < ν) (hS : 0 ≤ S) (hb : 0 < b) (hbT : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) : EnergyTubeBounds Ω ν b S F err := by
  obtain ⟨C,R,c,M,β,q,e,g,hC,hR,hc,hw,he,ht,hdata⟩ := h
  exact ⟨C,R,c,M,β,q,e,g,hC,hR,hc,hw.energy hS hb hbT hF,he,ht,hdata⟩

end LocalizedBoundary
