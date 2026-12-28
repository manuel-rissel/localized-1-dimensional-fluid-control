module
public import SingleControl.WallReflection
public import SingleControl.MirrorWall
public import SingleControl.ReflectionPackets

/-! # Three implications of the reflection theorem -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial Set MeasureTheory
open Planar.ArcControl SingleControl.Inlet
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {dom : Domain Ω Γ} {p : Densities c} {φ : ℝ → ℝ}

/-- Assertion (iv) in physical variables. -/
def FromRest (dom : Domain Ω Γ) (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∃ ν T : ℝ, 0 < ν ∧ 0 < T ∧
    ∃ (α : ℝ → ℝ) (u : Wall.Motion p φ ν T 0 α),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo 0 T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧ u.U 0 = 0 ∧ ⟪u.U T, val Ω (Wall.KOne dom)⟫_ℝ ≠ 0

/-- A physical reflection in any straight line is an obstruction. -/
theorem FromRest.noReflection (h : FromRest dom p φ) (ht : Trace c φ) :
    NoReflection p φ :=
  noReflection_iff.mpr fun ⟨S,hs⟩ => from_rest_excludes_symmetry dom ht.smooth.continuous h S hs

theorem Steering.noReflection (h : Steering p φ) (dom : Domain Ω Γ) (ht : Trace c φ) :
    NoReflection p φ :=
  FromRest.noReflection (h.from_rest dom) ht

theorem LocalSaturation.noReflection (h : LocalSaturation dom p φ)
    (ht : Trace c φ) (ho : Overlap p φ) : NoReflection p φ :=
  (h.steering ht ho).noReflection dom ht

theorem reflection_implications (dom : Domain Ω Γ) (ht : Trace c φ) (ho : Overlap p φ) :
    (LocalSaturation dom p φ → Steering p φ) ∧
    (Steering p φ → FromRest dom p φ) ∧ (FromRest dom p φ → NoReflection p φ) :=
  ⟨fun h => h.steering ht ho, fun h => h.from_rest dom, fun h => h.noReflection ht⟩

end SingleControl.Reflection
