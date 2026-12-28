module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.EulerianCharacteristic

@[expose] public section

/-!
# Endpoint plateaus and periodicity of the Eulerian characteristic fields

The endpoint plateaus are deduced from the actual flow and fundamental ODEs
when their coefficients vanish on an interval.  The periodicity statements use
ordinary translation-equivariance of the genuine flow and translation
periodicity of its coefficient data.  They establish periodicity of the
literal inverse-flow formulas, not of an abstract selected field.
-/

open Set

namespace FlowAnalysis.CharacteristicGeometry

open CharacteristicControl EulerianCharacteristic

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A trajectory is constant on a convex interval where its actual velocity
vanishes.  This is the mean-value estimate applied to its genuine derivative. -/
theorem flow_apply_eq_of_velocity_zero (flow : ℝ → E ≃ E) (U : ℝ → E → E)
    {S : Set ℝ} (hS : Convex ℝ S)
    (hX : ∀ r ∈ S, ∀ ξ, HasDerivAt (fun s => flow s ξ) (U r (flow r ξ)) r)
    (hU : ∀ r ∈ S, ∀ x, U r x = 0) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (ξ : E) : flow b ξ = flow a ξ := by
  have hd : ∀ r ∈ S, HasDerivWithinAt (fun s => flow s ξ) 0 S r := by
    intro r hr
    simpa only [hU r hr] using (hX r hr ξ).hasDerivWithinAt
  have hn := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun r hr => (show ‖(0 : E)‖ ≤ (0 : ℝ) by simp)) ha hb
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [zero_mul] using hn) (norm_nonneg _)

/-- The Eulerian state equals the initial endpoint throughout an initial
plateau.  Neither constancy of the flow nor constancy of the fundamental map
is assumed: both follow from their actual ODEs. -/
theorem eulerianRawPath_initial_plateau (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V)
    (A : ℝ → E → V →L[ℝ] V) (U : ℝ → E → E)
    {S : Set ℝ} (hS : Convex ℝ S)
    (hX : ∀ r ∈ S, ∀ ξ, HasDerivAt (fun s => flow s ξ) (U r (flow r ξ)) r)
    (hfund : ∀ r ∈ S, ∀ ξ, HasDerivAt (fun s => (C ξ s : V →L[ℝ] V))
      (-(A r (flow r ξ)).comp (C ξ r : V →L[ℝ] V)) r)
    (hU : ∀ r ∈ S, ∀ x, U r x = 0) (hA : ∀ r ∈ S, ∀ x, A r x = 0)
    (hflow₀ : flow 0 = Equiv.refl E)
    (hC₀ : ∀ ξ, C ξ 0 = ContinuousLinearEquiv.refl ℝ V)
    (h0 : 0 ∈ S) {t : ℝ} (ht : t ∈ S)
    (hκ : ∀ r ∈ uIcc 0 t, ∀ x, κ r x = 0) (x : E) :
    eulerianRawPath flow C κ T v₀ v₁ t x = v₀ x := by
  let ξ := (flow t).symm x
  have hξ : ξ = x := by
    have he := flow_apply_eq_of_velocity_zero flow U hS hX hU h0 ht ξ
    simpa only [ξ, Equiv.apply_symm_apply, hflow₀, Equiv.refl_apply] using he.symm
  change rawPath (C ξ) (trajectoryCutoff flow κ ξ) T
    (v₀ ξ) (v₁ (flow T ξ)) t = v₀ x
  rw [rawPath_initial_plateau (C ξ) (fun r => A r (flow r ξ))
    (trajectoryCutoff flow κ ξ) T (v₀ ξ) (v₁ (flow T ξ)) hS
    (fun r hr => hfund r hr ξ) (fun r hr => hA r hr _) (hC₀ ξ) h0 ht
    (fun r hr => hκ r hr _)]
  exact congrArg v₀ hξ

/-- The same conclusion at the final endpoint follows from the remaining
cutoff integral being zero and the true flow/fundamental ODEs being stationary. -/
theorem eulerianRawPath_final_plateau (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V)
    (A : ℝ → E → V →L[ℝ] V) (U : ℝ → E → E)
    {S : Set ℝ} (hS : Convex ℝ S)
    (hX : ∀ r ∈ S, ∀ ξ, HasDerivAt (fun s => flow s ξ) (U r (flow r ξ)) r)
    (hfund : ∀ r ∈ S, ∀ ξ, HasDerivAt (fun s => (C ξ s : V →L[ℝ] V))
      (-(A r (flow r ξ)).comp (C ξ r : V →L[ℝ] V)) r)
    (hU : ∀ r ∈ S, ∀ x, U r x = 0) (hA : ∀ r ∈ S, ∀ x, A r x = 0)
    (hκcont : ∀ ξ, Continuous (trajectoryCutoff flow κ ξ))
    (hc : ∀ ξ, cumulativeWeight (trajectoryCutoff flow κ ξ) T ≠ 0)
    (hT : T ∈ S) {t : ℝ} (ht : t ∈ S)
    (hκ : ∀ r ∈ uIcc t T, ∀ x, κ r x = 0) (x : E) :
    eulerianRawPath flow C κ T v₀ v₁ t x = v₁ x := by
  let ξ := (flow t).symm x
  have hξ : flow T ξ = x := by
    have he := flow_apply_eq_of_velocity_zero flow U hS hX hU hT ht ξ
    simpa only [ξ, Equiv.apply_symm_apply] using he.symm
  change rawPath (C ξ) (trajectoryCutoff flow κ ξ) T
    (v₀ ξ) (v₁ (flow T ξ)) t = v₁ x
  rw [rawPath_final_plateau (C ξ) (fun r => A r (flow r ξ)) (hκcont ξ)
    T (v₀ ξ) (v₁ (flow T ξ)) hS
    (fun r hr => hfund r hr ξ) (fun r hr => hA r hr _) hT ht
    (fun r hr => hκ r hr _) (hc ξ)]
  exact congrArg v₁ hξ

omit [NormedSpace ℝ E] in
/-- Translation-equivariance passes to the genuine inverse flow. -/
theorem inverse_flow_add (flow : ℝ → E ≃ E) (q : E)
    (hflow : ∀ t x, flow t (x + q) = flow t x + q) (t : ℝ) (x : E) :
    (flow t).symm (x + q) = (flow t).symm x + q := by
  apply (flow t).injective
  simp only [Equiv.apply_symm_apply, hflow]

omit [NormedSpace ℝ E] in
theorem trajectoryCutoff_add (flow : ℝ → E ≃ E) (κ : ℝ → E → ℝ) (q : E)
    (hflow : ∀ t x, flow t (x + q) = flow t x + q)
    (hκ : ∀ t x, κ t (x + q) = κ t x) (ξ : E) :
    trajectoryCutoff flow κ (ξ + q) = trajectoryCutoff flow κ ξ := by
  funext t
  simp only [trajectoryCutoff, hflow, hκ]

omit [NormedSpace ℝ E] in
/-- The literal Eulerian state descends to the periodic quotient. -/
theorem eulerianRawPath_add (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V) (q : E)
    (hflow : ∀ t x, flow t (x + q) = flow t x + q)
    (hC : ∀ ξ t, C (ξ + q) t = C ξ t)
    (hκ : ∀ t x, κ t (x + q) = κ t x)
    (h₀ : ∀ x, v₀ (x + q) = v₀ x) (h₁ : ∀ x, v₁ (x + q) = v₁ x)
    (t : ℝ) (x : E) :
    eulerianRawPath flow C κ T v₀ v₁ t (x + q) =
      eulerianRawPath flow C κ T v₀ v₁ t x := by
  dsimp only [eulerianRawPath]
  rw [inverse_flow_add flow q hflow t x,
    trajectoryCutoff_add flow κ q hflow hκ, h₀, hflow, h₁]
  have hCe : C ((flow t).symm x + q) = C ((flow t).symm x) :=
    funext (hC ((flow t).symm x))
  rw [hCe]

omit [NormedSpace ℝ E] in
theorem eulerianRawControl_add (flow : ℝ → E ≃ E)
    (C : E → ℝ → V ≃L[ℝ] V) (κ : ℝ → E → ℝ) (T : ℝ) (v₀ v₁ : E → V) (q : E)
    (hflow : ∀ t x, flow t (x + q) = flow t x + q)
    (hC : ∀ ξ t, C (ξ + q) t = C ξ t)
    (hκ : ∀ t x, κ t (x + q) = κ t x)
    (h₀ : ∀ x, v₀ (x + q) = v₀ x) (h₁ : ∀ x, v₁ (x + q) = v₁ x)
    (t : ℝ) (x : E) :
    eulerianRawControl flow C κ T v₀ v₁ t (x + q) =
      eulerianRawControl flow C κ T v₀ v₁ t x := by
  dsimp only [eulerianRawControl]
  rw [inverse_flow_add flow q hflow t x,
    trajectoryCutoff_add flow κ q hflow hκ, h₀, hflow, h₁]
  have hCe : C ((flow t).symm x + q) = C ((flow t).symm x) :=
    funext (hC ((flow t).symm x))
  rw [hCe]

end

end FlowAnalysis.CharacteristicGeometry
