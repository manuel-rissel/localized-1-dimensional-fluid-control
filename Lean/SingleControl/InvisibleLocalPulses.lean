module
public import SingleControl.InvisibleSection

/-! # Local control along the specified pulse directions -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set Filter
open scoped Topology

open EndpointRank
variable {m : ℕ} {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : Type} [TopologicalSpace B] [AddCommGroup B] [Module ℝ B]
  [IsTopologicalAddGroup B] [ContinuousSMul ℝ B]

/-- The local inverse uses exactly the directions whose derivatives
formed the basis, with amplitudes tending to zero. -/
theorem local_pulses (i : B →L[ℝ] A) {P : A → E} {x : B}
    (han : AnalyticAt ℝ P (i x)) (d : Fin m → B) (v : Module.Basis (Fin m) ℝ E)
    (hv : ∀ j, v j = fderiv ℝ (P ∘ i) x (d j)) :
    ∃ t : E → Fin m → ℝ, Tendsto t (𝓝 (P (i x))) (𝓝 0) ∧
      Tendsto (fun y => x + ∑ k, t y k • d k) (𝓝 (P (i x))) (𝓝 x) ∧
      ∀ᶠ y in 𝓝 (P (i x)), P (i (x + ∑ k, t y k • d k)) = y := by
  let j := (v.constr ℝ d).toContinuousLinearMap
  have hj (k) : j (v k) = d k := v.constr_basis ℝ d k
  let a := i.comp j
  let f := fun z => P (i x + a z)
  have hd : HasFDerivAt (fun z => i x + a z) a 0 := a.hasFDerivAt.const_add _
  have hP : AnalyticAt ℝ P (i x + a 0) := by simpa using han
  have hf : AnalyticAt ℝ f 0 :=
    hP.comp (f := fun z => i x + a z) (analyticAt_const.add (a.analyticAt _))
  have hder : fderiv ℝ f 0 = (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap := by
    rw [show fderiv ℝ f 0 = _ from (hP.differentiableAt.hasFDerivAt.comp (0 : E) hd).fderiv,
      map_zero,add_zero]
    have he : ((fderiv ℝ P (i x)).comp a).toLinearMap = LinearMap.id := by
      refine v.ext fun k => ?_
      change (fderiv ℝ P (i x)) (i (j (v k))) = v k
      rw [hj]
      have h := hv k
      rw [(pullback i (x := x) han.differentiableAt.hasFDerivAt).fderiv] at h
      exact h.symm
    ext t
    exact DFunLike.congr_fun he t
  have h := hf.hasStrictFDerivAt
  rw [hder] at h
  let g := h.localInverse f (ContinuousLinearEquiv.refl ℝ E) 0
  have hx : f 0 = P (i x) := by simp [f]
  have ht : Tendsto g (𝓝 (f 0)) (𝓝 0) := h.localInverse_tendsto
  let t := v.equivFun ∘ g
  have he (y : E) : ∑ k, t y k • d k = j (g y) := by
    have hy := congrArg j (v.sum_repr (g y))
    simp only [map_sum,map_smul,hj] at hy
    exact hy
  rw [← hx]
  refine ⟨t,?_,?_,?_⟩
  · have h₁ := (v.equivFun.toLinearMap.continuous_of_finiteDimensional.tendsto 0).comp ht
    rwa [map_zero] at h₁
  · simp_rw [he]
    simpa using (tendsto_const_nhds (x := x)).add ((j.continuous.tendsto 0).comp ht)
  · filter_upwards [h.eventually_right_inverse] with y hy
    rw [he,map_add]
    exact hy

theorem local_pulses_observed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (i : B →L[ℝ] A) {P : A → X} {Q : B → X} (hQ : Q = P ∘ i) (L : X →L[ℝ] E)
    (han : AnalyticOnNhd ℝ P univ) (x : B) (d : Fin m → B) (v : Module.Basis (Fin m) ℝ E)
    (hv : ∀ j, v j = fderiv ℝ (L ∘ Q) x (d j)) :
    ∃ t : E → Fin m → ℝ, Tendsto t (𝓝 (L (Q x))) (𝓝 0) ∧
      Tendsto (fun y => x + ∑ k, t y k • d k) (𝓝 (L (Q x))) (𝓝 x) ∧
      ∀ᶠ y in 𝓝 (L (Q x)), L (Q (x + ∑ k, t y k • d k)) = y := by
  subst Q
  have ht : AnalyticAt ℝ (L ∘ P) (i x) := (L.analyticAt _).comp (han _ (mem_univ _))
  exact local_pulses i (x := x) (P := L ∘ P) ht d v hv

end SingleControl.Invisible
