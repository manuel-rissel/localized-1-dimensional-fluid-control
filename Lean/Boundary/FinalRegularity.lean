module
public import Boundary.StrongEvolution
public import Boundary.TerminalValue
public import Boundary.HalfCurl
public import Boundary.ShortCurl
public import Boundary.CurlTrace

/-!
# The final interval with both boundary signals zero

The terminal velocity is strong at any positive time. Its vorticity
trace supplies the segment used for gluing. The two scalar comparisons
follow from strong evolution, with a shared force for the first and an
unforced reference for the second. No auxiliary regularity hypothesis is
needed for this part of the control proof.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {Δ : ℝ}

theorem Domain.final_regularity (h : Domain Ω Γ) (c : Chart Ω Γ)
    (hν : 0 < ν) (hΔ : 0 < Δ) (hT : Δ < T) {F : ℝ → H Ω} (hf : MemLp F 2 τ) :
    FinalRegularity c ν T Δ F := by
  have he := h.strong_evolution hν
  obtain ⟨S,hS⟩ := h.terminal_values hν he hT hf
  refine ⟨S,hS,?_,Free.half_curl h hν he hT hf hS,Free.short_curl h hν he hΔ hT hf hS⟩
  intro d hd z a
  obtain ⟨p⟩ := he d hd.1 z _ (Free.shift_force hf hd.1.le (hd.2.trans hT).le) a
  exact p.regular h c hd.1.le

theorem Domain.free_interval (h : Domain Ω Γ) (c : Chart Ω Γ)
    (hν : 0 < ν) (hΔ : 0 < Δ) (hT : Δ < T) {F : ℝ → H Ω} (hf : MemLp F 2 τ)
    (u₀ : H Ω) : FreeIntervalData c ν T Δ u₀ F :=
  (h.final_regularity c hν hΔ hT hf).interval h hν hT hf u₀

end LocalizedBoundary
