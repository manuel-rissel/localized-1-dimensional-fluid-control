module
public import SingleControl.InjectSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Injection for compact families of finite-dimensional vorticity targets -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter SingleControl.Ages LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {w h : Fin (n+1) → Plane → ℝ} {q : Fin (n+1) → Scalar Ω} {v : Fin (n+1) → ℝ}


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Set E} {L : E →ₗ[ℝ] Scalar Ω} {η ζ : ℝ}


/-- Simultaneous approximation at viscosity one by the auxiliary vorticity
trace and an instantaneous Hamiltonian motion. The incoming vorticity and
the error in the realized outgoing vorticity may each have norm up to θ. -/
theorem simultaneous_injection (dom : Domain Ω Γ)
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x)
    (hm : ∃ x ∈ frontier Ω, ψ x ≠ 0) (hd : 0 < d) (hc : IsCompact D)
    (hL : Regular L) (hW : IsCompact W) (he : 0 < η) (hz : 0 < ζ) :
    ∃ θ > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r^2 < d ∧
      ∃ α : E →ₗ[ℝ] (ℝ → ℝ),
        (∀ y, ContDiff ℝ ∞ (α y)) ∧
        (∀ k, Continuous fun p : E × ℝ => iteratedDeriv k (α p.1) p.2) ∧
        (∃ C : Set ℝ, IsCompact C ∧ C ⊆ Ioo 0 (r^2) ∧ ∀ y, tsupport (α y) ⊆ C) ∧
        (∀ y ∈ W, ∀ t ∈ Icc 0 (r^2), |∫ s in (0:ℝ)..t, α y s| < η) ∧
        ∃ f ∈ Hamilton.motions Ω, ∃ g ∈ Hamilton.motions Ω,
          Function.LeftInverse g f ∧ Function.RightInverse g f ∧ ∃ hg : MeasurePreserving g μ μ,
          ∀ y ∈ W, Reaches dom ψ D r θ ζ hg (α y) (L y) := by
  obtain ⟨w,hw,⟨M,hM,hw'⟩,c,hc'⟩ := coordinates dom hL (Module.finBasis ℝ E)
  obtain ⟨R,hR⟩ := hW.exists_bound_of_continuousOn c.continuous_of_finiteDimensional.continuousOn
  obtain ⟨θ,hθ,h⟩ := hamiltonian_injection dom hψ hn hm hw hw' hM hd hc R he hz
  refine ⟨θ,hθ,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨hp,ht,a,ha,hb,f,hf,g,hg,hl,hr,hg',h'⟩ := hr
  have hh (y) : ContDiff ℝ ∞ (a.comp c y) := (ha (c y)).1
  have hs (y) : tsupport (a.comp c y) ⊆ Ioo 0 (r^2) := (ha (c y)).2
  exact ⟨hp,ht,a.comp c,hh,derivatives_continuous hh,support_common hs,
    fun y hy => hb _ (hR y hy),f,hf,g,hg,hl,hr,hg',
    fun y hy => h' _ (hR y hy) _ (hc' y)⟩

end SingleControl.Injection
