module

public import SingleControl.PulseLoad
import Mathlib.Tactic.Abel

/-!
# The equation with jumps in energy coordinates

The velocity test z has curl w. The gradient of its stream is the
inverse rotation of its value. The equation specifies the unperturbed
Navier–Stokes terms separately from the true packet flux and jumps.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {h T Δ C K : ℝ} {dom : Domain (interior A) Γ} {Z : ℝ → Scalar (interior A)}

def testGradient {Ω : Set Plane} (z : X Ω) := -turnField Ω (val Ω z)

/-- This starting value is required at the translated initial time.
One can start on an interior interval where the curl is in L². -/
structure Auxiliary.Equation (q : Auxiliary dom T Δ h C p Z)
    (l : VelocityInterpolation (interior A) K) (x : H (interior A))
    (u : V (interior A) T) (F : Load (interior A) T) : Prop where
  represents : ∀ᵐ t ∂time T, val (interior A) (u t) = recover dom (Z t)
  initial : recover dom (Z 0) = x
  integrated : ∀ z : X (interior A), CoefficientLaw T
    (fun t => ⟪recover dom (Z t),val (interior A) z⟫_ℝ) (fun t => rhs l 1 u F t z)
    p (fun i => Flux.total dom (p i) (q.P i) Z q.Y q.W) (testGradient z)
    (jumpPair dom q.old q.moved q.incoming (curl (interior A) z))

variable {l : VelocityInterpolation (interior A) K} {x : H (interior A)}
  {u : V (interior A) T} {F : Load (interior A) T} {q : Auxiliary dom T Δ h C p Z}

theorem Auxiliary.Equation.modes (a : q.Equation l x u F) (m : DirichletModes (interior A))
    (i : m.ι) :
    ∀ᵐ t ∂time T, ⟪(m.velocity i).val,val (interior A) (u t)⟫_ℝ =
      dom.coeff m x (rhs l 1 u F) i t +
        (q.prefixJump t (curl (interior A) (dom.modeJet m i)) -
          q.prefixFlux t (testGradient (dom.modeJet m i))) := by
  filter_upwards [a.represents,ae_restrict_mem measurableSet_Icc] with t ht ht'
  have he := a.integrated (dom.modeJet m i) t ht'
  dsimp only at he
  rw [dom.modeJet_val,a.initial,real_inner_comm,real_inner_comm _ x] at he
  rw [ht,he,Domain.coeff,intervalIntegral.integral_of_le ht'.1,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,prefixJump,prefixFlux]
  abel

theorem Auxiliary.mode_variation (q : Auxiliary dom T Δ h C p Z) (m : DirichletModes (interior A))
    (i : m.ι) :
    Variation T (variationCost dom C (curl (interior A) (dom.modeJet m i)))
      (fun t => ⟪recover dom (Z t),(m.velocity i).val⟫_ℝ) := by
  have he : recover dom (curl (interior A) (dom.modeJet m i)) = (m.velocity i).val := by
    change val (interior A) (reconstruction dom.curl_bijective
      (curl (interior A) (dom.modeJet m i))) = _
    rw [reconstruction_curl,dom.modeJet_val]
  have h := q.variation (curl (interior A) (dom.modeJet m i))
  rwa [he] at h

end SingleControl.Pulse.Cartesian
