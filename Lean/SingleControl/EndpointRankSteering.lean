module
public import SingleControl.EndpointRankDensity

/-! # Observation rank on a topological vector space of smooth controls -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set Filter Metric
open scoped Topology Asymptotics

variable {A E X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Type} [TopologicalSpace B] [AddCommGroup B] [Module ℝ B]

/-- Pull the derivative in the analytic norm back to a genuine derivative
on the smooth control space equipped with its own topology. -/
theorem pullback (i : B →L[ℝ] A) {P : A → E} {x : B} {D : A →L[ℝ] E}
    (hd : HasFDerivAt P D (i x)) : HasFDerivAt (P ∘ i) (D.comp i) x := by
  have h := hd.isLittleOTVS.comp_tendsto (i.continuous.tendsto x)
  have he : (fun y => y - i x) ∘ i = i ∘ (fun y => y - x) := by
    funext y
    simp
  rw [he] at h
  apply HasFDerivAt.of_isLittleOTVS
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub] using
    h.trans_isBigOTVS i.isBigOTVS_comp

/-- Uniform steering of compact sets with controls continuous in the norm
used for the analytic dependence argument. -/
def Steering (i : B →L[ℝ] A) (R : B → X → Prop) : Prop :=
  ∀ V : Set X, IsCompact V → ∀ δ : ℝ, 0 < δ →
    ∃ f : V → B, Continuous (i ∘ f) ∧ ∀ y, ∃ x, R (f y) x ∧ ‖x - y.val‖ < δ

variable [FiniteDimensional ℝ E]

/-- Only approximate steering is used to produce a continuous approximate
right inverse of the observed map. -/
theorem near_identity {i : B →L[ℝ] A} {R : B → X → Prop} (h : Steering i R)
    (L : X →L[ℝ] E) (hL : Function.Surjective L) {P : A → E}
    (hp : ∀ u x, R u x → P (i u) = L x) :
    ∃ f : C(closedBall (0 : E) 1, A), ∀ y : closedBall (0 : E) 1,
      ‖(y:E) - P (f y)‖ < 1/2 := by
  obtain ⟨J,hJ⟩ := ControlFoundations.Projection.exists_regular_lift (ContinuousLinearMap.id ℝ X)
    (fun x => subset_closure ⟨x,rfl⟩) L hL
  have he (y : E) : L (J y) = y := hJ y
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp (L.continuous.continuousAt (x := 0))
    (1/2) (by norm_num)
  let V := J '' closedBall (0 : E) 1
  let j : closedBall (0 : E) 1 → V := fun y => ⟨J y,mem_image_of_mem _ y.property⟩
  have hj : Continuous j := (J.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨g,hg,hclose⟩ := h V ((isCompact_closedBall _ _).image J.continuous) δ hδ
  refine ⟨⟨i ∘ g ∘ j,hg.comp hj⟩,fun y => ?_⟩
  obtain ⟨x,hx,hy⟩ := hclose (j y)
  have hs : dist (x - J y) 0 < δ := by rw [dist_zero_right]; exact hy
  have hc := hsmall hs
  change ‖(y:E) - P (i (g (j y)))‖ < 1/2
  rw [hp _ _ hx, norm_sub_rev]
  simpa only [map_sub, he, map_zero, dist_zero_right] using hc

variable [ContinuousAdd B] [ContinuousSMul ℝ B]

/-- Corollary on local variation, reduced to the two mathematical inputs
of compact steering and analytic dependence in the weaker norm. -/
theorem of_steering {m : ℕ} (b : Module.Basis (Fin m) ℝ E)
    {i : B →L[ℝ] A} (hi : Function.Surjective i) {R : B → X → Prop} (h : Steering i R)
    (L : X →L[ℝ] E) (hL : Function.Surjective L) {P : A → E}
    (han : AnalyticOnNhd ℝ P univ) (hp : ∀ u x, R u x → P (i u) = L x) :
    Differentiable ℝ (P ∘ i) ∧
    ∃ (d : Fin m → B) (U : Set B), IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, ∃ v : Module.Basis (Fin m) ℝ E,
        ∀ j, v j = fderiv ℝ (P ∘ i) x (d j) := by
  have hd (x : B) := pullback i (x := x) (han (i x) (mem_univ _)).differentiableAt.hasFDerivAt
  obtain ⟨f,hf⟩ := near_identity h L hL hp
  obtain ⟨d,U,ho,hu,hb⟩ := basis_on_open_dense b han i hi f hf
  refine ⟨fun x => (hd x).differentiableAt, d,U,ho,hu,fun x hx => ?_⟩
  obtain ⟨v,hv⟩ := hb x hx
  refine ⟨v,fun j => ?_⟩
  rw [(hd x).fderiv]
  exact hv j

end SingleControl.EndpointRank
