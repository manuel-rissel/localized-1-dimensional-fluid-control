module
public import SingleControl.Curvature

/-! # Recovering curvature from the actual normal derivative of the bracket

The two copies have common Dirichlet and inward derivative data as
functions of arclength. All tangential equalities follow by
differentiation. The normal derivative test is imposed on the quotient,
before the curvature calculation.
-/
@[expose] public noncomputable section
namespace SingleControl.Rigidity
open Filter Set
open scoped Topology

/-- An extension in (arclength, inward distance) coordinates. -/
structure Collar where
  u : ℝ → ℝ → ℝ

namespace Collar
def trace (U : Collar) (s : ℝ) := U.u s 0
def tangent (U : Collar) (s d : ℝ) := deriv (fun t => U.u t d) s
def inward (U : Collar) (s d : ℝ) := deriv (U.u s) d
def wall (U : Collar) (s : ℝ) := U.inward s 0

def jet (U : Collar) (s : ℝ) : Jet :=
  ⟨deriv U.trace s, U.wall s, deriv (deriv U.trace) s, deriv U.wall s, deriv (U.inward s) 0⟩

/-- The mixed partials agree at the wall. The equation is evaluated at
distance zero in the arclength chart with metric factor 1 - κ d. -/
structure Solution (U : Collar) (k s : ℝ) : Prop where
  mixed : HasDerivAt (U.tangent s) (deriv U.wall s) 0
  twice : DifferentiableAt ℝ (U.inward s) 0
  harmonic : deriv (U.inward s) 0 = k * U.wall s - deriv (deriv U.trace) s

def bracket (U V : Collar) (k s d : ℝ) : ℝ :=
  (U.tangent s d * V.inward s d - U.inward s d * V.tangent s d) / (1 - k * d)

def Copy (U V : Collar) (s : ℝ) : Prop :=
  U.trace =ᶠ[𝓝 s] V.trace ∧ U.wall =ᶠ[𝓝 s] V.wall

variable {U V U' V' : Collar} {k k' s : ℝ}

theorem Copy.jets (h : Copy U U' s) : Jet.Matches 1 (U.jet s) (U'.jet s) := by
  simp only [Jet.Matches,jet,one_mul]
  exact ⟨h.1.deriv_eq.symm,h.2.eq_of_nhds.symm,h.1.deriv.deriv_eq.symm,h.2.deriv_eq.symm⟩

theorem derivative (hu : Solution U k s) (hv : Solution V k s) :
    deriv (bracket U V k s) 0 = Jet.normal k (U.jet s) (V.jet s) := by
  have hu' : Jet.Harmonic k (U.jet s) := hu.harmonic
  have hv' : Jet.Harmonic k (V.jet s) := hv.harmonic
  exact (Jet.differentiated hu' hv' hu.mixed hu.twice.hasDerivAt hv.mixed hv.twice.hasDerivAt
    rfl rfl rfl rfl).deriv

/-- The first trace has unit slope at the point, while the second is
a bump supported away from the point with a nonzero normal response. -/
def Responses (k k' s : ℝ) : Prop :=
  ∃ U V U' V' : Collar, Solution U k s ∧ Solution V k s ∧
    Solution U' k' s ∧ Solution V' k' s ∧ Copy U U' s ∧ Copy V V' s ∧
    deriv U.trace s = 1 ∧ V.trace =ᶠ[𝓝 s] 0 ∧ V.wall s ≠ 0 ∧
    deriv (bracket U V k s) 0 = deriv (bracket U' V' k' s) 0

theorem Responses.eq (h : Responses k k' s) : k = k' := by
  obtain ⟨U,V,U',V',hu,hv,hu',hv',cu,cv,ha,hb,hd,hb'⟩ := h
  rw [derivative hu hv,derivative hu' hv'] at hb'
  have hz : (V.jet s).s = 0 := hb.deriv_eq.trans (by simp)
  exact Jet.curvature_of_bump (by norm_num : (1:ℝ)^2 = 1) cu.jets cv.jets
    ha hz hd (by rwa [one_mul])

end Collar
end SingleControl.Rigidity
