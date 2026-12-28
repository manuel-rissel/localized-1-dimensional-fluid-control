module
public import Planar.TorusRotation.Periodic

/-! # Linearized periodic flow with a time-dependent source -/

@[expose] public noncomputable section
namespace SingleControl.OrbitDifference
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.RotationEquations (mixed mixed_add mixed_sub)
open ControlFoundations.ScalarForcing (mixed_flip mixed_expand mixed_scale)
open ControlFoundations.AdjointMean (average)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {A : Submodule ℝ H1} {u v D F : SmoothField} {Y Z W U : ℝ → SmoothField}
variable {s S t a b : ℝ}

/-- At each time one can freeze the value of the source. Only the
derivative at the chosen instant is used. -/
theorem frozen_derivative
    (hz : HasDerivAt (fun x => realize 1 (Z x)) (realize 1 D - mixed 1 (Y t) (Z t)) t)
    (ht : t ∈ Icc s S) (hw : Linearized Y s S W) (he : W t = Z t) :
    HasDerivAt (fun x => realize 1 (Z x) - (x-t) • realize 1 D - realize 1 (W x)) 0 t := by
  have h := (hz.sub (((hasDerivAt_id' t).sub_const t).smul_const
    (realize 1 D))).sub (hw.deriv 1 t ht)
  rw [he,one_smul,sub_right_comm (realize 1 D),sub_self,zero_sub] at h
  change HasDerivAt _ (-mixed 1 (Y t) (Z t) - -mixed 1 (Y t) (Z t)) _ at h
  rwa [sub_self] at h

theorem terminal_derivative (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (hp : PreservesFrom A Y S) (hsol : D ∈ solenoidalFields)
    (hd : physicalMean D = 0) (hD : realize 1 D ∈ A)
    {W : ℝ → ℝ → SmoothField}
    (hw : ∀ t ∈ Icc s S, Linearized Y 0 S (W t) ∧ W t t = Z t)
    (φ : H1 →L[ℝ] ℝ) (hφ : ∀ y ∈ A, φ y = 0)
    (ht : t ∈ Icc s S)
    (hz : HasDerivAt (fun x => realize 1 (Z x)) (realize 1 D - mixed 1 (Y t) (Z t)) t) :
    HasDerivWithinAt (fun x => φ (realize 1 (W x S))) 0 (Icc s S) t := by
  obtain ⟨K,hk⟩ := family_through (Z := fun _ => D) hy hs (fun _ _ => hsol)
  obtain ⟨C,h⟩ := corrected_bound hy hs hp hd hD hk hw φ hφ
  obtain ⟨hW,hW'⟩ := hw t ht
  apply slope_zero (C := C) (frozen_derivative hz ht (subinterval hW hs.1 le_rfl) hW')
  intro x hx
  rw [hW',sub_self,zero_smul,sub_zero,sub_self,dist_zero_right]
  exact h t ht x hx

theorem torus_return (hy : Driven F S Y) (hs : s ∈ Icc (0:ℝ) S)
    (hc : IsClosed (A : Set H1)) (hp : PreservesFrom A Y S)
    (hz : ∀ t ∈ Icc s S, Z t ∈ solenoidalFields)
    (hD : ∀ t ∈ Icc s S, ∃ D ∈ solenoidalFields, physicalMean D = 0 ∧ realize 1 D ∈ A ∧
      HasDerivAt (fun x => realize 1 (Z x)) (realize 1 D - mixed 1 (Y t) (Z t)) t)
    (hz₀ : physicalMean (Z s) = 0) (he : realize 1 (Z s) ∈ A) :
    realize 1 (Z S) ∈ A := by
  rcases hs.2.eq_or_lt with heq|hlt
  · rwa [← heq]
  obtain ⟨W,hw⟩ := family_through hy hs hz
  apply (Separation.mem_iff_all_annihilators_vanish A hc _).mpr
  intro φ hφ
  let f := fun t => φ (realize 1 (W t S))
  have hder (t : ℝ) (ht : t ∈ Icc s S) : HasDerivWithinAt f 0 (Icc s S) t := by
    obtain ⟨D,hsol,hd,hm,hz'⟩ := hD t ht
    exact terminal_derivative hy hs hp hsol hd hm hw φ hφ ht hz'
  have hh := constant_of_derivWithin_zero (fun t ht => (hder t ht).differentiableWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).derivWithin
      (uniqueDiffOn_Icc hlt _ (Ico_subset_Icc_self ht))) S (right_mem_Icc.mpr hs.2)
  obtain ⟨hws,hws'⟩ := hw s (left_mem_Icc.mpr hs.2)
  have h₀ := hφ _ (hp s hs _ (subinterval hws hs.1 le_rfl) (by rwa [hws']) (by rwa [hws']))
  unfold f at hh
  rwa [(hw S (right_mem_Icc.mpr hs.2)).2,h₀] at hh

end SingleControl.OrbitDifference
