module
public import SingleControl.InvisibleDetection
public import SingleControl.FoldRigidity

/-! # Detecting the reflection by the constant-curl observation -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl Reflection
variable {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ} {a : ℝ}

/-- The same physical observation characterizes symmetry for every
choice of positive viscosity and every terminal window. -/
theorem detects_iff (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) (ho : Inlet.Overlap p φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    NoReflection p φ ↔ ∃ u : space a T true, Detects dom p φ ν u := by
  constructor
  · intro hn
    have h := ((reflection_criterion dom hφ ho).2.1.mp hn).1
    obtain ⟨u,y,hy,he⟩ := exact_detection dom h hν ha hat
    refine ⟨u,y,hy,?_⟩
    rw [he]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Wall.KOne_ne_zero dom))
  · rintro ⟨u,hu⟩
    rw [noReflection_iff]
    rintro ⟨S,h⟩
    exact symmetric_silent dom hφ h hν ha hat u hu

theorem reflection_silent (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) (ho : Inlet.Overlap p φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    (¬NoReflection p φ) ↔ ∀ u : space a T true, ¬Detects dom p φ ν u := by
  rw [detects_iff dom hφ ho hν ha hat,not_exists]

/-- A detecting pulse can achieve the full squared norm of the field
of constant unit curl. Detecting pulses are open and dense in the
smooth topology, and persist along every detecting ray near zero. -/
theorem nonlinear_detection (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    (ho : Inlet.Overlap p φ) (hn : NoReflection p φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    (∃ (u : space a T true) (y : X Ω), wallEnd p φ ν a T 0 0 u y ∧
      ⟪val Ω y,val Ω (Wall.KOne dom)⟫_ℝ = ‖val Ω (Wall.KOne dom)‖^2) ∧
    GenericDetection dom p φ ν a T := by
  have h := ((reflection_criterion dom hφ ho).2.1.mp hn).1
  exact ⟨exact_detection dom h hν ha hat,generic_of_control dom hφ h hν ha hat⟩

end SingleControl.Invisible
