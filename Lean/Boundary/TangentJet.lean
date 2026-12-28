module
public import Boundary.Hodge

/-!
# Tangent velocity reconstructed from vorticity
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set

variable {Ω Γ : Set Plane}

/-- View a solenoidal tangent velocity as an H¹ jet. -/
def tangentJet (v : X Ω) : H1 Ω := ⟨v.val, v.property.1⟩

/-- The H¹ jet with prescribed curl and zero normal component. -/
def Domain.tangent (h : Domain Ω Γ) (z : Scalar Ω) : H1 Ω :=
  tangentJet (reconstruction h.curl_bijective z)

end LocalizedBoundary
