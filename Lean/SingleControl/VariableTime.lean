module
public import SingleControl.VariableDual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Joint continuity in both energy norms and the dual time derivative -/
@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {κ μ ν T t : ℝ} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {z y : ℝ → Scalar Ω} {W V : ℝ → H Ω} {z₀ y₀ : Scalar Ω} {M K : ℝ}
  {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

variable {ι : Type*} {l : Filter ι} {L' : ι → ℝ → Scalar Ω →L[ℝ] H Ω}
  {F' W' : ι → ℝ → H Ω} {z' : ι → ℝ → Scalar Ω} {z₀' : ι → Scalar Ω} {ν' : ι → ℝ}
open SingleControl.EndpointRank

namespace Fields
variable {Q : Type*} [TopologicalSpace Q] {q : Q} {p : ι → Q}
  {b : Q → Fields Ω} {e : Fields Ω}

def DerivativeLimit (T : ℝ) (l : Filter ι) (z' : ι → ℝ → Scalar Ω) (z : ℝ → Scalar Ω) : Prop :=
  ∃ (u : ℝ → negativeSpace Ω) (u' : ι → ℝ → negativeSpace Ω),
    HasTimeDerivative T z u ∧ (∀ i, HasTimeDerivative T (z' i) (u' i)) ∧
      L2limit T l u' u

theorem derivative_limit (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ)
    (h : WeakFlux T z F) (h' : ∀ i, WeakFlux T (z' i) (F' i)) (ha : L2limit T l F' F) :
    DerivativeLimit T l z' z :=
  ⟨_,_,time_derivative h hf,fun i => time_derivative (h' i) (hf' i),
    pull_limit ha hf hf' (dirichletGradient Ω)⟩

theorem Solves.vary_derivative (hv : Tendsto ν' l (𝓝 ν)) (h : Family dom b T) (hp : Tendsto p l (𝓝 q))
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ)
    (r : (b q).Solves dom ν T F z₀ z W)
    (r' : ∀ i, (b (p i)).Solves dom (ν' i) T (F' i) (z₀' i) (z' i) (W' i))
    (hz : Tendsto z₀' l (𝓝 z₀)) (hF : L2limit T l F' F) :
    DerivativeLimit T l z' z := by
  have ha := r.total_flux (h.valid q)
  have hb (i) := (r' i).total_flux (h.valid (p i))
  exact derivative_limit ha.1 (fun i => (hb i).1) ha.2 (fun i => (hb i).2)
    (r.vary_total hv h hp hν hT hf hf' r' hz hF)

end Fields

end Planar.FreeControl

