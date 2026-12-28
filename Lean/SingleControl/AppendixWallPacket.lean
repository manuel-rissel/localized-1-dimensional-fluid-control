module
public import SingleControl.AppendixWallLift
public import SingleControl.PulseUniformTerminal

/-! # First variation of a full wall with arbitrarily many distinct packet traces -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Passive SingleControl.CollarWave
variable {Ω E Γ A : Set Plane} {L δ R : ℝ} {f : Frame L} {q : ℝ → ℝ}
  {m : ℕ} {φ : Fin m → ℝ → ℝ} {Y : Plane → Plane}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}

theorem packet_domain (dom : Domain Ω Γ) :
    ∃ (A : Set Plane) (L : ℝ) (f : Frame L) (E : Set Plane) (δ R : ℝ),
      Ω = interior A ∧ Tube f A E δ ∧ Band f (interior A) E δ R := by
  obtain ⟨L,f,E,δ,R,h⟩ := band_exists dom
  exact ⟨closure Ω,L,f,E,δ,R,h.regular.symm,h.tube,by rw [h.regular]; exact h⟩

theorem packets (b : Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ) (hy : Field M Y)
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (d : ListData m) : Solvable f A Y d φ δ := by
  intro j r hr
  obtain ⟨s,_,hs⟩ := b.harmonic_lift dom (hper j) (hφ j)
  exact solvable tube dom hy s.smooth hs d j r hr

/-- No inlet, positivity, nonvanishing, or common-profile assumption enters
the packet theorem. The moments are those of the genuine Cartesian passive
equation, tested against every smooth Dirichlet function. -/
theorem sparse_moments (b : Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ) (hq : ContDiff ℝ ∞ q) (hp : Function.Periodic q L)
    (h₀ : (∫ x in (0:ℝ)..L, q x) = 0) :
    ∃ (s : Switched.Stream) (u : H1 (interior A))
      (M : Scalar (interior A) →L[ℝ] H (interior A)),
      let Y := Extension.field s.ψ
      s.Harmonic (interior A) ∧ curlJet (interior A) u.val = 0 ∧
      ⇑(u.val 0) =ᵐ[volume.restrict (interior A)] (fun x => vector (Y x)) ∧
      Field M Y ∧ f.flux Y = q ∧
      ∀ (m : ℕ) (φ : Fin m → ℝ → ℝ), (∀ j, ContDiff ℝ ∞ (φ j)) →
      (∀ j, Function.Periodic (φ j) L) → ∀ d : ListData m,
      Solvable f A Y d φ δ ∧
      (∀ j, ∃! D, WallFunctional tube Y d φ j D) ∧
      (∀ j t, direction f Y d φ j t = d.A j * φ j t * (d.valid j).M (d.A j * q t)) ∧
      ∀ ξ : Plane → ℝ, ContDiff ℝ ∞ ξ → (∀ x ∈ frontier A, ξ x = 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ∀ n : ℕ, ∀ i : Fin n, ∀ x : ℝ,
      (∃ v : Fin m → Flow, ∀ j, ForSlot f A Y (φ j) (d.slots x h hh (i,j)) (v j)) ∧
      (∀ v : Fin m → Flow, (∀ j, ForSlot f A Y (φ j) (d.slots x h hh (i,j)) (v j)) →
      |moments d x h hh i A v ξ + h * d.averaged (response f Y d φ ξ) x h i| < ε*h) := by
  obtain ⟨s,hs,hf⟩ := primitive_lift b dom hq hp h₀
  obtain ⟨u,M,hu,he,hy⟩ := stream_multiplier dom s hs
  refine ⟨s,u,M,hs,hu,he,hy,hf,?_⟩
  intro m φ hφ hper d
  have hv := packets b tube dom hy hφ hper d
  exact ⟨hv,tube.response_functional dom hy.smooth hφ hper hv,
    fun _ _ => by rw [direction,hf],fun _ hξ hw _ hε =>
      tube.cell_estimate hy.smooth hφ hper hξ hw hv hε⟩

end SingleControl.AppendixWall
