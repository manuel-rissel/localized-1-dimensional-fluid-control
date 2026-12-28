module

public import Planar.InteriorProof.WallSpace

/-!
# Coordinates on the span of the rigid wall weights

The two translation potentials and the radial quadratic give three
raw weights, with possible linear dependence. Restriction to their
span retains every normal evaluation, including for a circular wall.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial

/-- Replace the ambient coordinate space by the span of the wall
values, choosing a basis only after restriction to this span. -/
theorem wall_coordinates {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (z : C(WallParameter,Y)) (hz : (∫ t, z t ∂angularMeasure) = 0) :
    ∃ (n : ℕ) (b : C(WallParameter,Fin n → ℝ)) (J : (Fin n → ℝ) →L[ℝ] Y),
      (∫ t, b t ∂angularMeasure) = 0 ∧ Submodule.span ℝ (range b) = ⊤ ∧
      ∀ t, J (b t) = z t := by
  let M := Submodule.span ℝ (range z)
  let n := Module.finrank ℝ M
  let e : M ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ M).equivFun.toContinuousLinearEquiv
  let f : WallParameter → M := fun t => ⟨z t, Submodule.subset_span (mem_range_self t)⟩
  have hf : Continuous f := z.continuous.subtype_mk _
  let b : C(WallParameter, Fin n → ℝ) := ⟨fun t => e (f t), e.continuous.comp hf⟩
  let J : (Fin n → ℝ) →L[ℝ] Y := M.subtypeL.comp e.symm.toContinuousLinearMap
  have hJ : Function.Injective J := Subtype.val_injective.comp e.symm.injective
  have he (t) : J (b t) = z t := congrArg Subtype.val (e.symm_apply_apply (f t))
  refine ⟨n,b,J,?_,?_,he⟩
  · have hb : Integrable (fun t => b t) angularMeasure :=
      b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply hJ
    rw [← J.integral_comp_comm hb,map_zero]
    simp_rw [he]
    exact hz
  · have hi : J '' range b = range z := by
      rw [← range_comp, show J ∘ b = z from funext he]
    have hmap : (Submodule.span ℝ (range b)).map J.toLinearMap = M :=
      (Submodule.map_span J.toLinearMap (range b)).trans (congrArg (Submodule.span ℝ) hi)
    apply top_unique
    intro y _
    have hy : J y ∈ (Submodule.span ℝ (range b)).map J.toLinearMap := by
      rw [hmap]
      exact (e.symm y).property
    obtain ⟨x,hx,hxy⟩ := hy
    exact hJ hxy ▸ hx

private def coordinateRow (p : Four) : (Plane × ℝ) →L[ℝ] ℝ where
  toFun y := p.first * y.1.1 + p.second * y.1.2 + p.radial * y.2
  map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' := by intro a x; simp; ring
  cont := by fun_prop

/-- Differentiate the three boundary potentials. Their integrals over
the closed curve vanish by the fundamental theorem of calculus. -/
theorem rigid_weights {γ : ℝ → Plane} (hγ : ContDiff ℝ 1 γ)
    (he : γ Real.pi = γ (-Real.pi)) :
    ∃ (n : ℕ) (b : C(WallParameter,Fin n → ℝ))
      (coeff : Four → (Fin n → ℝ) →ₗ[ℝ] ℝ),
      (∫ t, b t ∂angularMeasure) = 0 ∧ Submodule.span ℝ (range b) = ⊤ ∧
      ∀ p : Four, ∀ t : WallParameter, coeff p (b t) = -deriv (p.eval ∘ γ) t.val := by
  let G : ℝ → Plane × ℝ := fun t => (γ t, Profile.sq (γ t))
  have hg : ContDiff ℝ 1 G := by
    unfold G Profile.sq
    fun_prop
  have hd : Differentiable ℝ G := hg.differentiable (by simp)
  have hc : Continuous (deriv G) := hg.continuous_deriv le_rfl
  let z : C(WallParameter, Plane × ℝ) :=
    ⟨fun t => -deriv G t.val, hc.neg.comp continuous_subtype_val⟩
  have hz : (∫ t, z t ∂angularMeasure) = 0 := by
    change (∫ t : WallParameter, -deriv G t.val ∂Measure.comap Subtype.val volume) = 0
    rw [integral_neg,integral_subtype_comap measurableSet_Icc (deriv G),
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable _ _)]
    simp [G,he]
  obtain ⟨n,b,J,hb,hs,hJ⟩ := wall_coordinates z hz
  refine ⟨n,b,fun p => ((coordinateRow p).comp J).toLinearMap,hb,hs,?_⟩
  intro p t
  have heval : p.eval ∘ γ = fun s => p.constant + coordinateRow p (G s) := by
    funext s
    simp [Four.eval,coordinateRow,G]
    ring
  have hh := ((coordinateRow p).hasFDerivAt.comp_hasDerivAt t.val
    (hd t.val).hasDerivAt).const_add p.constant
  change coordinateRow p (J (b t)) = _
  rw [hJ,heval]
  change coordinateRow p (-deriv G t.val) = _
  rw [map_neg]
  exact congrArg Neg.neg hh.deriv.symm

end Planar.Interior
