module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalForcedReference
public import FlowAnalysis.ShiftedRemainderFromFree
public import FlowAnalysis.HydrodynamicError

@[expose] public section

/-!
# The hydrodynamic remainder extracted from an actual forced solution

The remainder is the actual physical subtraction
`w(r) = u(delta*r) - delta^{-1} * U(r)`. It is not an independently
supplied curve. Its spatial regularity, endpoint cancellations, physical
recovery, genuine Sobolev derivative, and perturbation equation are proved
from this definition and the original physical Navier--Stokes equation.

The final reference corollaries use the actual physical reference interface.
The auxiliary-force identity is an explicit algebraic hypothesis, satisfied
by the independently constructed physical auxiliary forcing.
No evolving bound or singular-limit conclusion is assumed or asserted.

Solenoidality is claimed only on rescaled time [0,1], because a physical
reference supplies its equation and divergence only on [0,delta]. No
unjustified all-real divergence condition is introduced.
-/

noncomputable section

namespace FlowAnalysis.PhysicalHydrodynamicRemainder

open Set RealSmoothSobolev TorusSobolev CoreTransportSobolev PhysicalStress
open PhysicalScaling PhysicalForcedReference PhysicalQuadratic ViscousProfiles
open Periodization

abbrev Plane := ℝ × ℝ

/-- The literal remainder extracted from the actual physical state. -/
def remainder (U u : ℝ → SmoothField) (δ r : ℝ) : SmoothField :=
  u (δ * r) - δ⁻¹ • U r

theorem remainder_apply (U u : ℝ → SmoothField) (δ r : ℝ) (p : Plane) :
    (remainder U u δ r : Plane → Plane) p =
      (u (δ * r) : Plane → Plane) p - δ⁻¹ • (U r : Plane → Plane) p := rfl

theorem remainder_smooth (U u : ℝ → SmoothField) (δ r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (remainder U u δ r : Plane → Plane) := smooth _

theorem remainder_periodic (U u : ℝ → SmoothField) (δ r : ℝ)
    (p : Plane) (n : Lattice) :
    (remainder U u δ r : Plane → Plane) (p + shift 1 n) =
      (remainder U u δ r : Plane → Plane) p := periodic _ p n

theorem realize_remainder (m : ℕ) (U u : ℝ → SmoothField) (δ r : ℝ) :
    realize m (remainder U u δ r) =
      realize m (u (δ * r)) - δ⁻¹ • realize m (U r) := by
  simp only [remainder, map_sub, map_smul]

/-- The divergence conclusion has exactly the rescaled physical interval. -/
theorem remainder_divergence (U u : ℝ → SmoothField) {δ : ℝ} (hδ : 0 ≤ δ)
    (hUd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U r : Plane → Plane) p = 0)
    (hud : ∀ t ∈ Icc (0 : ℝ) δ, ∀ p, divergence (u t : Plane → Plane) p = 0)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (p : Plane) :
    divergence (remainder U u δ r : Plane → Plane) p = 0 := by
  rw [remainder, ShiftedRemainderFromFree.divergence_sub,
    ShiftedRemainderFromFree.divergence_smul,
    hud (δ * r) (ShiftedRemainderFromFree.scaled_time_mem hδ hr),
    hUd r hr, mul_zero, sub_zero]

/-- The return background vanishes at the initial endpoint. -/
theorem remainder_initial (U u : ℝ → SmoothField) (δ : ℝ) (hU : U 0 = 0) :
    remainder U u δ 0 = u 0 := by
  simp only [remainder, mul_zero, hU, smul_zero, sub_zero]

/-- The return background vanishes at the terminal endpoint. -/
theorem remainder_terminal (U u : ℝ → SmoothField) (δ : ℝ) (hU : U 1 = 0) :
    remainder U u δ 1 = u δ := by
  simp only [remainder, mul_one, hU, smul_zero, sub_zero]

theorem realize_remainder_initial (m : ℕ) (U u : ℝ → SmoothField)
    (δ : ℝ) (hU : U 0 = 0) : realize m (remainder U u δ 0) = realize m (u 0) := by
  rw [remainder_initial U u δ hU]

theorem realize_remainder_terminal (m : ℕ) (U u : ℝ → SmoothField)
    (δ : ℝ) (hU : U 1 = 0) : realize m (remainder U u δ 1) = realize m (u δ) := by
  rw [remainder_terminal U u δ hU]

theorem recovery_at_scaled_time (U u : ℝ → SmoothField) (δ r : ℝ) :
    δ⁻¹ • U r + remainder U u δ r = u (δ * r) := by
  unfold remainder
  abel

/-- Reassembling the extracted remainder recovers the original physical
curve at every physical time, not just at the two endpoints. -/
theorem timeRescaledField_recovery (U u : ℝ → SmoothField)
    {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    timeRescaledField (fun r => (U r : Plane → Plane))
      (fun r => (remainder U u δ r : Plane → Plane)) δ t = (u t : Plane → Plane) := by
  have ht : δ * (t / δ) = t := by field_simp
  funext p
  change δ⁻¹ • (U (t / δ) : Plane → Plane) p +
    ((u (δ * (t / δ)) : Plane → Plane) p -
      δ⁻¹ • (U (t / δ) : Plane → Plane) p) = _
  rw [ht]
  abel

theorem timeRescaledSobolev_recovery (m : ℕ) (U u : ℝ → SmoothField)
    {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    timeRescaledSobolev m (fun r => (U r : Plane → Plane))
      (fun r => (remainder U u δ r : Plane → Plane))
      (fun r => smooth (U r)) (fun r => smooth (remainder U u δ r))
      (fun r => periodic (U r)) (fun r => periodic (remainder U u δ r)) δ t =
        realize m (u t) := by
  apply planarSobolev_congr
  exact timeRescaledField_recovery U u hδ t

theorem timeRescaledSobolev_curve_recovery (m : ℕ) (U u : ℝ → SmoothField)
    {δ : ℝ} (hδ : δ ≠ 0) :
    timeRescaledSobolev m (fun r => (U r : Plane → Plane))
      (fun r => (remainder U u δ r : Plane → Plane))
      (fun r => smooth (U r)) (fun r => smooth (remainder U u δ r))
      (fun r => periodic (U r)) (fun r => periodic (remainder U u δ r)) δ =
        fun t => realize m (u t) :=
  funext (timeRescaledSobolev_recovery m U u hδ)

/-- The derivative is obtained by composing the actual physical curve
with delta*r and subtracting the actual background derivative. -/
theorem remainder_hasDerivAt (m : ℕ) (U u : ℝ → SmoothField)
    (δ r : ℝ) (Udot udot : Sobolev (m : ℝ))
    (hU : HasDerivAt (fun t => realize m (U t)) Udot r)
    (hu : HasDerivAt (fun t => realize m (u t)) udot (δ * r)) :
    HasDerivAt (fun t => realize m (remainder U u δ t))
      (δ • udot - δ⁻¹ • Udot) r := by
  have hd : HasDerivAt (fun t : ℝ => δ * t) δ r := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id r).const_mul δ
  have h := (hu.scomp r hd).fun_sub (hU.fun_const_smul δ⁻¹)
  simpa only [Function.comp_def, realize_remainder] using h

/-- The original physical equation transfers backwards through the exact
rescaling identity. All supplied derivative vectors are genuine derivatives;
the conclusion concerns the remainder extracted from the original solution. -/
theorem perturbationResidual_eq_zero (m : ℕ) (U u : ℝ → SmoothField)
    {δ : ℝ} (hδ : δ ≠ 0) (ν r : ℝ) (Udot udot f g : Sobolev (m : ℝ))
    (hU : HasDerivAt (fun t => realize m (U t)) Udot r)
    (hu : HasDerivAt (fun t => realize m (u t)) udot (δ * r))
    (hphysical : navierStokesResidual m (u (δ * r)) (smooth _) (periodic _) udot f ν = 0)
    (hforce : f = scaledAuxiliaryForce m (U r) (smooth _) (periodic _) Udot g δ ν) :
    perturbationResidual m (U r) (remainder U u δ r)
      (smooth _) (smooth _) (periodic _) (periodic _)
      (δ • udot - δ⁻¹ • Udot) g δ ν = 0 := by
  apply HydrodynamicError.perturbation_equation_of_physical_solution m
    (fun s => (U s : Plane → Plane)) (fun s => (remainder U u δ s : Plane → Plane))
    (fun s => smooth _) (fun s => smooth _) (fun s => periodic _) (fun s => periodic _)
    Udot (δ • udot - δ⁻¹ • Udot) g δ ν r hδ hU
    (remainder_hasDerivAt m U u δ r Udot udot hU hu)
  have hp : navierStokesResidual m (u (δ * r)) (smooth _) (periodic _)
      (deriv (fun s => realize m (u s)) (δ * r))
      (scaledAuxiliaryForce m (U r) (smooth _) (periodic _) Udot g δ ν) ν = 0 := by
    rw [hu.deriv, ← hforce]
    exact hphysical
  simpa only [timeRescaledField_recovery U u hδ,
    timeRescaledSobolev_curve_recovery m U u hδ] using hp

/-- The actual reference equation supplies the physical derivative vector. -/
def referenceDerivative {ν δ : ℝ} (v : Reference ν δ) (m : ℕ)
    (Udot : ℝ → Sobolev (m : ℝ)) (r : ℝ) : Sobolev (m : ℝ) :=
  δ • PhysicalControlReachability.rhs m ν (v.state (δ * r))
    (field v.force (δ * r)) - δ⁻¹ • Udot r

theorem reference_remainder_divergence {ν δ : ℝ} (v : Reference ν δ)
    (U : ℝ → SmoothField) (hδ : 0 ≤ δ)
    (hUd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U r : Plane → Plane) p = 0)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (p : Plane) :
    divergence (remainder U v.state δ r : Plane → Plane) p = 0 :=
  remainder_divergence U v.state hδ hUd v.divergence r hr p

theorem reference_remainder_hasDerivAt {ν δ : ℝ} (v : Reference ν δ)
    (m : ℕ) (U : ℝ → SmoothField) (Udot : ℝ → Sobolev (m : ℝ))
    (hδ : 0 ≤ δ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
    (hU : HasDerivAt (fun t => realize m (U t)) (Udot r) r) :
    HasDerivAt (fun t => realize m (remainder U v.state δ t))
      (referenceDerivative v m Udot r) r :=
  remainder_hasDerivAt m U v.state δ r (Udot r) _ hU
    (v.hasDerivAt m (δ * r) (ShiftedRemainderFromFree.scaled_time_mem hδ hr))

/-- The only forcing premise is the independently checkable equality with
the actual auxiliary force; the reference equation is used, not resupplied. -/
theorem reference_perturbationResidual_eq_zero {ν δ : ℝ} (v : Reference ν δ)
    (m : ℕ) (U : ℝ → SmoothField) (Udot g : ℝ → Sobolev (m : ℝ))
    (hδ : 0 < δ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
    (hU : HasDerivAt (fun t => realize m (U t)) (Udot r) r)
    (hforce : projection (m : ℝ) (realize m (field v.force (δ * r))) =
      scaledAuxiliaryForce m (U r) (smooth _) (periodic _) (Udot r) (g r) δ ν) :
    perturbationResidual m (U r) (remainder U v.state δ r)
      (smooth _) (smooth _) (periodic _) (periodic _)
      (referenceDerivative v m Udot r) (g r) δ ν = 0 := by
  apply perturbationResidual_eq_zero m U v.state (ne_of_gt hδ) ν r
    (Udot r) _ _ (g r) hU
    (v.hasDerivAt m (δ * r) (ShiftedRemainderFromFree.scaled_time_mem hδ.le hr)) ?_ hforce
  unfold navierStokesResidual PhysicalControlReachability.rhs
  abel

/-- The extracted physical remainder satisfies the actual nonlinear
perturbation equation at every time in its rescaled solution interval. -/
theorem reference_remainder_equation {ν δ : ℝ} (v : Reference ν δ)
    (m : ℕ) (U : ℝ → SmoothField) (Udot g : ℝ → Sobolev (m : ℝ))
    (hδ : 0 < δ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
    (hU : HasDerivAt (fun t => realize m (U t)) (Udot r) r)
    (hforce : projection (m : ℝ) (realize m (field v.force (δ * r))) =
      scaledAuxiliaryForce m (U r) (smooth _) (periodic _) (Udot r) (g r) δ ν) :
    referenceDerivative v m Udot r +
      projectedMixed m (U r) (remainder U v.state δ r)
        (smooth _) (smooth _) (periodic _) (periodic _) +
      δ • (ν • viscousSobolev m (remainder U v.state δ r) (smooth _) (periodic _)) +
      δ • selfConvection m (remainder U v.state δ r) (smooth _) (periodic _) = g r :=
  sub_eq_zero.mp (reference_perturbationResidual_eq_zero v m U Udot g hδ r hr hU hforce)

/-- One extracted physical curve has the genuine derivative and equation
in every Sobolev order for which the background and force identities hold. -/
theorem reference_all_orders {ν δ : ℝ} (v : Reference ν δ)
    (U : ℝ → SmoothField) (Udot g : (m : ℕ) → ℝ → Sobolev (m : ℝ))
    (hδ : 0 < δ)
    (hU : ∀ (m : ℕ) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun t => realize m (U t)) (Udot m r) r)
    (hforce : ∀ (m : ℕ) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      projection (m : ℝ) (realize m (field v.force (δ * r))) =
        scaledAuxiliaryForce m (U r) (smooth _) (periodic _) (Udot m r) (g m r) δ ν) :
    ∀ (m : ℕ) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun t => realize m (remainder U v.state δ t))
        (referenceDerivative v m (Udot m) r) r ∧
      perturbationResidual m (U r) (remainder U v.state δ r)
        (smooth _) (smooth _) (periodic _) (periodic _)
        (referenceDerivative v m (Udot m) r) (g m r) δ ν = 0 := by
  intro m r hr
  exact ⟨reference_remainder_hasDerivAt v m U (Udot m) hδ.le r hr (hU m r hr),
    reference_perturbationResidual_eq_zero v m U (Udot m) (g m) hδ r hr
      (hU m r hr) (hforce m r hr)⟩

end FlowAnalysis.PhysicalHydrodynamicRemainder
