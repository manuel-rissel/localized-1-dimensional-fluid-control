module

public import SingleControl.WallExplicit
public import SingleControl.CalibrationBoundary

/-! # Theorem 2.2. Boundary control by the fixed profile (g − f, f) -/

@[expose] public noncomputable section
namespace SingleControl.Wall

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped ContDiff

/-- The profile is determined by the inlet and outlet densities. The same
scalar multiplies both traces for the full time interval. -/
theorem theorem_2_2 : BoundaryStatement :=
  Calibration.boundary

/-- Expanded conclusion, with a strict supremum bound and arbitrary final window. -/
theorem one_boundary_profile {Ω Γ : Set Plane} (dom : Domain Ω Γ) {c : Arcs Ω Γ}
    (p : Densities c) {ν T b ε ζ : ℝ}
    (hν : 0 < ν) (hb : 0 ≤ b) (ht : b < T) (hε : 0 < ε) (hζ : 0 < ζ)
    {x : H Ω} (hx : x ∈ Solenoidal Ω) {F : ℝ → H Ω}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) {k : ℕ} (hk : 1 ≤ k)
    (L : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : X Ω) :
    ∃ (α : ℝ → ℝ) (u : Motion p p.u ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ ‖y-v‖ < ε ∧ L y = L v :=
  (theorem_2_2 Ω Γ dom c p).explicit hν hb ht hε hζ hx hF hk L v

end SingleControl.Wall
