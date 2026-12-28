module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Constant

/-! # Differentiation and polarization of the Euler nonlinearity -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open RealSmoothSobolev (realize_injective)
open CoreTransportSobolev (projectedMixed)
open ControlFoundations.RotationEquations (mixed)
open ControlFoundations.ScalarForcing (mixed_flip mixed_expand mixed_scale mixed_limit)
open PhysicalControlReachability (rhs)
open PhysicalQuadratic (selfConvection)
open LinearizedVorticityOperator (realize_mixed)
variable {A : Submodule ℝ H1} {u v D F : SmoothField} {Y Z W U : ℝ → SmoothField}
variable {s S t a b : ℝ}

open ControlFoundations.RotationEquations (mixed_add mixed_sub)
open ControlFoundations.AdjointMean (average)

/-- An all-time smooth Euler trajectory with a constant force. -/
structure Entire (F : SmoothField) (Y : ℝ → SmoothField) : Prop where
  force : F ∈ solenoidalFields
  zero : physicalMean F = 0
  sol : ∀ t, Y t ∈ solenoidalFields
  mean : ∀ t, physicalMean (Y t) = 0
  deriv : ∀ n t, HasDerivAt (fun s => realize n (Y s)) (realize n (F-B (Y t))) t

theorem Entire.driven (h : Entire F Y) (S : ℝ) : Driven F S Y := by
  refine ⟨h.force,fun t _ => h.sol t,?_⟩
  intro n t _
  simpa only [map_sub,realize_B] using h.deriv n t

theorem Entire.shift (h : Entire F Y) (a : ℝ) : Entire F (fun t => Y (a+t)) := by
  refine ⟨h.force,h.zero,fun _ => h.sol _,fun _ => h.mean _,?_⟩
  intro n t
  have hd := (h.deriv n (a+t)).scomp t ((hasDerivAt_id' t).const_add a)
  rw [one_smul] at hd
  exact hd

def tangent (F u : SmoothField) := F-B u

theorem Entire.tangent_sol (h : Entire F Y) (t : ℝ) : tangent F (Y t) ∈ solenoidalFields :=
  solenoidalFields.sub_mem h.force (B_sol _)

theorem Entire.tangent_mean (h : Entire F Y) (t : ℝ) : physicalMean (tangent F (Y t)) = 0 := by
  change average (F - B (Y t)) = 0
  rw [map_sub,show average F = 0 from h.zero,show average (B (Y t)) = 0 from B_mean (h.sol t),
    sub_zero]

theorem diagonal (n : ℕ) (u : SmoothField) :
    mixed n u u = (2:ℝ) • realize n (B u) := by
  rw [B,map_smul,realize_mixed,smul_inv_smul₀ two_ne_zero]
  rfl

theorem quadratic_diff (n : ℕ) (u v : SmoothField) :
    mixed n (u+v) (u-v) = (2:ℝ) • (realize n (B u) - realize n (B v)) := by
  rw [mixed_expand,mixed_sub,mixed_sub,mixed_flip n v u,diagonal,diagonal,smul_sub]
  abel

/-- Differentiation is taken two Sobolev orders higher. -/
theorem B_deriv (n : ℕ) (h : HasDerivAt (fun r => realize (n+2) (Y r)) (realize (n+2) v) t) :
    HasDerivAt (fun r => realize n (B (Y r))) (mixed n (Y t) v) t := by
  let Q : ℝ → SmoothField := fun r => (r-t)⁻¹ • (Y r - Y t)
  have hQ : Tendsto (fun r => realize (n+2) (Q r)) (𝓝[≠] t) (𝓝 (realize (n+2) v)) := by
    simpa only [funext (slope_def_module _ t),Q,map_smul,map_sub] using h.tendsto_slope
  have hY : Tendsto (fun r => realize (n+2) (Y r + Y t)) (𝓝[≠] t)
      (𝓝 (realize (n+2) (Y t + Y t))) := by
    simp only [map_add]
    exact (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  have he (r : ℝ) : (2:ℝ)⁻¹ • mixed n (Y r + Y t) (Q r) =
      slope (fun s => realize n (B (Y s))) t r := by
    rw [slope_def_module]
    unfold Q
    rw [mixed_scale,quadratic_diff,smul_comm (2:ℝ)⁻¹,inv_smul_smul₀ two_ne_zero]
  have hd := (mixed_limit n hY hQ).const_smul (2:ℝ)⁻¹
  rw [funext he,mixed_expand,← two_smul ℝ (mixed n (Y t) v),
    inv_smul_smul₀ (show (2:ℝ) ≠ 0 by norm_num)] at hd
  exact hasDerivAt_iff_tendsto_slope.mpr hd

theorem Entire.tangent_deriv (h : Entire F Y) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => realize n (tangent F (Y r))) (-mixed n (Y t) (tangent F (Y t))) t := by
  simp only [tangent,map_sub]
  exact (B_deriv n (h.deriv (n+2) t)).const_sub (realize n F)

theorem mixed_shift (n : ℕ) (h : B (u-v) = 0) :
    mixed n u v = realize n (B u) + realize n (B v) := by
  have he := diagonal n (u-v)
  have hm (x y z : SmoothField) : mixed n (x-y) z = mixed n x z - mixed n y z := by
    rw [mixed_flip,mixed_sub,mixed_flip n z x,mixed_flip n z y]
  rw [hm,mixed_sub,mixed_sub,h,map_zero,smul_zero,diagonal,diagonal,mixed_flip n v u] at he
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp (show (2:ℝ) •
      (mixed n u v - (realize n (B u) + realize n (B v))) = 0 from ?_)).resolve_left two_ne_zero
  rw [← neg_zero,← he]
  simp only [two_smul]
  abel

end Planar.TorusCriterion
