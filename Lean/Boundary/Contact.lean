module
public import Boundary.PathWindow
public import Boundary.SplitSignal
public import Boundary.DriftRemainder

/-!
# Geometric conditions for comparison

The first condition concerns the Dirichlet stream function in a collar.
The other conditions specify where a narrow neighbourhood of a curve may
meet nonzero wall data. They make no assertion about a parabolic limit.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Filter
open scoped Topology

variable {Ω Γ : Set Plane}

def curlVelocity (h : Domain Ω Γ) : Scalar Ω →L[ℝ] H Ω :=
  (val Ω).comp (reconstruction h.curl_bijective).toContinuousLinearMap

/-- Estimate for data bounded by B in a collar of width q and by ε
outside the collar. The case q = 0 includes bounded spatial data. -/
def ThinVelocity (h : Domain Ω Γ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (q B ε : ℝ), 0 ≤ q → 0 ≤ B → 0 ≤ ε → ∀ z : Scalar Ω,
    (∀ᵐ x ∂volume.restrict Ω, |z x| ≤ B) →
    (∀ᵐ x ∂volume.restrict Ω, q < Metric.infDist x (frontier Ω) → |z x| ≤ ε) →
    ∀ᵐ x ∂volume.restrict Ω, ‖curlVelocity h z x‖ ≤ C * (B*q + ε)

abbrev Drift (Ω : Set Plane) := ℝ → Scalar Ω →L[ℝ] H Ω

/-- The terminal outflow pulse leaves a positive time after reversal. -/
def ReversalWindows (ν S : ℝ) (D : ℝ → Drift Ω) (f : ℝ → Plane → ℝ)
    (e : ℝ → ℝ → ℝ) : Prop :=
  ∃ R L c : ℝ, 0 < R ∧ 0 ≤ L ∧ 0 < c ∧ ∀ᶠ δ in 𝓝[>] 0,
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S),
      accumulated (e δ) t + fourthRoot δ < R → ∀ᵐ x ∂volume.restrict Ω,
      L * (accumulated (e δ) t + fourthRoot δ) < Metric.infDist x (frontier Ω) →
      PathWindow (D δ) (δ*ν) t 0 f x 0 0 (c / Real.sqrt δ)) ∧
    (accumulated (e δ) S + fourthRoot δ < R → ∀ᵐ x ∂volume.restrict Ω,
      PathWindow (D δ) (δ*ν) S 0 f x 0 0 (c / Real.sqrt δ))

/-- Initial labels and incoming values read by the limiting transport.
The width may depend on the limiting point and the requested tolerance. -/
def TransportWindows (ν S : ℝ) (D : ℝ → Drift Ω) (f : ℝ → ℝ → Plane → ℝ)
    (e : ℝ → ℝ → ℝ) (q : TestSpace Ω) (k : ℝ → Scalar Ω) : Prop :=
  ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) →
    ∀ᵐ x ∂volume.restrict Ω, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℝ, 0 < d ∧
      ∀ᶠ n in atTop, accumulated (e (u n)) S < d →
        PathWindow (D (u n)) (u n*ν) S q.val (f (u n)) x (k (u n) x) ρ (d / u n)

end LocalizedBoundary
