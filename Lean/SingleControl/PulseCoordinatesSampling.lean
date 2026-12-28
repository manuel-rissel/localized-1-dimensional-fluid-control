module
public import SingleControl.PulseCoordinatesShift
public import Planar.WallData.Sampler

/-! # Sampling a uniformly bounded family of physical displacement fields -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData.Coordinates
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian
open scoped ContDiff Topology ENNReal

variable {Ω Γ A : Set Plane} {η : Type} [Fintype η] {V : Plane → Plane}
    {W : η → Plane → Plane}

/-- Only the restriction to the fluid is relevant for membership in
the fixed space. The ambient extensions can differ outside the domain. -/
theorem spatial_span (dom : Domain Ω Γ) (hv : ContinuousOn V (closure Ω))
    (hw : ∀ j, ContinuousOn (W j) (closure Ω))
    (h : (fun x : Ω => V x) ∈ Submodule.span ℝ (range (fun j (x : Ω) => W j x))) :
    spatial dom hv ∈ Submodule.span ℝ (range (samples dom hw)) := by
  rw [← Fintype.range_linearCombination] at h ⊢
  obtain ⟨b,hb⟩ := h
  rw [Fintype.linearCombination_apply] at hb
  refine ⟨b,?_⟩
  rw [Fintype.linearCombination_apply]
  apply Lp.ext
  have he (j) : ⇑(samples dom hw j) =ᵐ[volume.restrict Ω] fun x => vectorEquiv (W j x) :=
    spatial_ae dom (hw j)
  filter_upwards [sum_ae he b,spatial_ae dom hv,ae_restrict_mem dom.isOpen.measurableSet]
    with x hs hx hi
  have hu := congrFun hb ⟨x,hi⟩
  rw [Finset.sum_apply] at hu
  rw [hs,hx,← vectorEquiv_apply]
  simpa only [map_sum,Pi.smul_apply,map_smul] using congrArg vectorEquiv hu

theorem spatial_bound (dom : Domain Ω Γ) (hv : ContinuousOn V (closure Ω))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ closure Ω, ‖vector (V x)‖ ≤ M) :
    ‖spatial dom hv‖ ≤ (measureUnivNNReal (volume.restrict Ω) : ℝ) ^
      (2 : ℝ≥0∞).toReal⁻¹ * M := by
  let _ := Planar.WallData.finite dom
  apply Lp.norm_le_of_ae_bound hM
  filter_upwards [spatial_ae dom hv,ae_restrict_mem dom.isOpen.measurableSet] with x he hx
  rw [he]
  exact hb x (subset_closure hx)

variable {κ : ℕ → Type} {m : ℕ} {h : ℕ → ℝ}
    {U : ∀ n, κ n × Fin m → Plane → Plane}
    {S : ∀ n, κ n × Fin m → Set Plane} {F : ∀ n, κ n × Fin m → Plane → Plane}

/-- Pass the unscaled physical remainder estimate to spatial L² classes. -/
theorem physical_expansion (dom : Domain (interior A) Γ)
    (hv : ∀ n i, ContinuousOn (U n i) (closure (interior A)))
    (hs : ∀ ξ : Plane → ℝ, ContDiff ℝ ∞ ξ → (∀ x ∈ frontier A, ξ x = 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ ε n ∧ ∀ i,
        ∃ r : Scalar (interior A), ‖r‖ ≤ h n * ε n ∧
          Motion.testShift (S n i) (F n i) ξ =ᵐ[volume.restrict (interior A)] fun x =>
            h n * fderiv ℝ ξ x (U n i x) + r x) :
    TestExpansion A h (fun n i => spatial dom (hv n i)) S F := by
  intro ξ hξ h₀
  obtain ⟨ε,hε,he⟩ := hs ξ hξ h₀
  refine ⟨ε,hε,?_⟩
  filter_upwards [he] with n hn
  refine ⟨hn.1,fun i => ?_⟩
  obtain ⟨r,hr,ht⟩ := hn.2 i
  refine ⟨r,hr,?_⟩
  filter_upwards [ht,spatial_ae dom (hv n i)] with x hx hV
  rw [hx,hV,← vectorEquiv_apply,vectorEquiv.symm_apply_apply]

end SingleControl.ImpulseData.Coordinates
