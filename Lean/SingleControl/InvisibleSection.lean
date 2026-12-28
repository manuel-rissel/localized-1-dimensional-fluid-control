module
public import SingleControl.EndpointRankControl
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Local inversion with convergence in the smooth topology -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set Filter EndpointRank
open scoped Topology
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : Type} [TopologicalSpace B] [AddCommGroup B] [Module ℝ B]
  [IsTopologicalAddGroup B] [ContinuousSMul ℝ B]

/-- Local right inverse on the span of finitely many smooth controls. -/
theorem local_section (i : B →L[ℝ] A) {P : A → E} {x : B}
    (han : AnalyticAt ℝ P (i x))
    (hsurj : LinearMap.range (fderiv ℝ (P ∘ i) x).toLinearMap = ⊤) :
    ∃ u : E → B, Tendsto u (𝓝 (P (i x))) (𝓝 x) ∧
      ∀ᶠ y in 𝓝 (P (i x)), P (i (u y)) = y := by
  rw [(pullback i (x := x) han.differentiableAt.hasFDerivAt).fderiv] at hsurj
  obtain ⟨k,hk⟩ := LinearMap.exists_rightInverse_of_surjective _ hsurj
  let j := k.toContinuousLinearMap
  let d := i.comp j
  let f := fun t => P (i x + d t)
  have hd : HasFDerivAt (fun t => i x + d t) d 0 := d.hasFDerivAt.const_add _
  have hP : AnalyticAt ℝ P (i x + d 0) := by simpa using han
  have hf : AnalyticAt ℝ f 0 :=
    hP.comp (f := fun t => i x + d t) (analyticAt_const.add (d.analyticAt _))
  have hder : fderiv ℝ f 0 = (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap := by
    rw [show fderiv ℝ f 0 = _ from (hP.differentiableAt.hasFDerivAt.comp (0 : E) hd).fderiv,
      map_zero,add_zero]
    ext t
    exact DFunLike.congr_fun hk t
  have h := hf.hasStrictFDerivAt
  rw [hder] at h
  let g := h.localInverse f (ContinuousLinearEquiv.refl ℝ E) 0
  have hx : f 0 = P (i x) := by simp [f]
  rw [← hx]
  refine ⟨fun y => x + j (g y),?_,?_⟩
  · have ht : Tendsto g (𝓝 (f 0)) (𝓝 0) := h.localInverse_tendsto
    simpa using (tendsto_const_nhds (x := x)).add ((j.continuous.tendsto 0).comp ht)
  · filter_upwards [h.eventually_right_inverse] with y hy
    rw [map_add]
    exact hy

/-- At any point where the derivatives of the specified controls form a
basis, all nearby observations are realized by small perturbations. -/
theorem local_of_basis {m : ℕ} (i : B →L[ℝ] A) {P : A → E} {x : B}
    (han : AnalyticAt ℝ P (i x)) (d : Fin m → B) (v : Module.Basis (Fin m) ℝ E)
    (hv : ∀ j, v j = fderiv ℝ (P ∘ i) x (d j)) :
    ∃ u : E → B, Tendsto u (𝓝 (P (i x))) (𝓝 x) ∧
      ∀ᶠ y in 𝓝 (P (i x)), P (i (u y)) = y := by
  apply local_section i han
  apply top_unique
  rw [← v.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact ⟨d j,(hv j).symm⟩

end SingleControl.Invisible
