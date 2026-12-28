module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallQuadratic
public import Planar.Linearised.WallQuadraticContinuity

/-! # Classical curl and support of the projected wall nonlinearity

Both projected fields have smooth representatives up to the wall.
Their curls obey (4.4) pointwise and vanish outside the supports of
the input curls. We use the zero extension of each curl when taking
its support, so the statements do not depend on the smooth extension
chosen for a velocity outside the fluid.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Quadratic

open Set Filter LocalizedBoundary FlowAnalysis
open LocalizedBoundary.Spatial (Plane Solenoidal)
open PhysicalStress (divergence transport stressDivergence)
open GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ) {u v : Plane → Plane}
set_option maxHeartbeats 600000

/-- Any choice of smooth representatives of the physical projections
is continuous in the C∞ topology when the input family is. -/
theorem continuous_project {X : Type*} [TopologicalSpace X] {U V : X → Plane → Plane}
    (hu : ∀ t, ContDiff ℝ ∞ (U t)) (hv : ∀ t, ContDiff ℝ ∞ (V t))
    (he : ∀ t, realize dom 0 (jets dom 0 (hv t)) = project Ω (realize dom 0 (jets dom 0 (hu t))))
    (hc : ∀ j, Continuous (fun t => restrictedDerivative dom (hu t) j)) :
    ∀ j, Continuous (fun t => restrictedDerivative dom (hv t) j) := by
  apply (continuous_iff dom hv).mpr
  intro m
  apply ((leray dom m).continuous.comp ((continuous_iff dom hu).mp hc m)).congr
  intro t
  apply realize_injective dom m
  rw [Function.comp_apply,realize_leray,realize_jets dom m (hu t),realize_jets dom m (hv t),he]

def curlSupport (Ω : Set Plane) (u : Plane → Plane) := tsupport (Ω.indicator (planarCurl u))

include dom in
private theorem vanishing {x : Plane} (hx : x ∈ Ω) (hs : x ∉ curlSupport Ω u) :
    fderiv ℝ (planarCurl u) x = 0 := by
  have he : planarCurl u =ᶠ[𝓝 x] Ω.indicator (planarCurl u) :=
    (dom.isOpen.eventually_mem hx).mono (fun _ hy => (indicator_of_mem hy _).symm)
  exact he.fderiv_eq.trans (fderiv_of_notMem_tsupport ℝ hs)

private theorem support_inside {z : Plane → Plane} {B : Set Plane} (hc : IsClosed B)
    (he : ∀ x ∈ Ω, x ∉ B → planarCurl z x = 0) : curlSupport Ω z ⊆ B := by
  refine closure_minimal ?_ hc
  intro x hx
  by_contra hn
  apply hx
  by_cases ho : x ∈ Ω
  · exact (indicator_of_mem ho _).trans (he x ho hn)
  · exact indicator_of_notMem ho _

include dom in
theorem tensor_curl (hu : ContDiff ℝ ∞ u) (hdu : ∀ x ∈ Ω, divergence u x = 0)
    (x : Plane) (hx : x ∈ closure Ω) :
    planarCurl (stressDivergence (tensor u)) x = fderiv ℝ (planarCurl u) x (u x) := by
  have he : EqOn (planarCurl (stressDivergence (tensor u)))
      (fun z => fderiv ℝ (planarCurl u) z (u z)) Ω := by
    intro z hz
    have h : stressDivergence (tensor u) =ᶠ[𝓝 z] transport u u :=
      (dom.isOpen.eventually_mem hz).mono fun y hy => tensor_transport hu y (hdu y hy)
    have h₁ : (fun y => (stressDivergence (tensor u) y).1) =ᶠ[𝓝 z]
        fun y => (transport u u y).1 := h.mono fun _ hh => congrArg Prod.fst hh
    have h₂ : (fun y => (stressDivergence (tensor u) y).2) =ᶠ[𝓝 z]
        fun y => (transport u u y).2 := h.mono fun _ hh => congrArg Prod.snd hh
    refine Eq.trans ?_ (transport_curl hu z (hdu z hz))
    simp only [planarCurl,PhysicalStress.directional,h₁.fderiv_eq,h₂.fderiv_eq]
  exact he.closure (planarCurl_contDiff (raw_smooth hu)).continuous
    (((planarCurl_contDiff hu).continuous_fderiv (by simp)).clm_apply hu.continuous) hx

theorem convection_curl (hu : ContDiff ℝ ∞ u) (hdu : ∀ x ∈ Ω, divergence u x = 0) :
    ∃ (z : Plane → Plane) (hz : ContDiff ℝ ∞ z),
      (∀ m, convection dom m hu = jets dom m hz) ∧
      realize dom 0 (jets dom 0 hz) ∈ Solenoidal Ω ∧
      (∀ x ∈ closure Ω, divergence z x = 0) ∧
      (∀ x ∈ closure Ω, planarCurl z x = fderiv ℝ (planarCurl u) x (u x)) ∧
      curlSupport Ω z ⊆ curlSupport Ω u := by
  obtain ⟨z,hz,he,hd,hc⟩ := smooth_leray dom (raw_smooth hu)
  have hf (x : Plane) (hx : x ∈ closure Ω) :
      planarCurl z x = fderiv ℝ (planarCurl u) x (u x) :=
    (hc hx).trans (tensor_curl dom hu hdu x hx)
  refine ⟨z,hz,he,?_,hd,hf,support_inside (isClosed_tsupport _) ?_⟩
  · rw [← he,realize_leray]
    exact project_mem _
  · intro x hx hs
    rw [hf x (subset_closure hx),vanishing dom hx hs]
    rfl

theorem linearized_curl (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hdu : ∀ x ∈ Ω, divergence u x = 0) (hdv : ∀ x ∈ Ω, divergence v x = 0) :
    ∃ (z : Plane → Plane) (hz : ContDiff ℝ ∞ z),
      (∀ m, linearized dom m hu hv = jets dom m hz) ∧
      realize dom 0 (jets dom 0 hz) ∈ Solenoidal Ω ∧
      (∀ x ∈ closure Ω, divergence z x = 0) ∧
      (∀ x ∈ closure Ω, planarCurl z x =
        fderiv ℝ (planarCurl v) x (u x) + fderiv ℝ (planarCurl u) x (v x)) ∧
      curlSupport Ω z ⊆ curlSupport Ω u ∪ curlSupport Ω v := by
  obtain ⟨z,hz,he,hd,hc⟩ := smooth_leray dom (stress_smooth hu hv)
  have hf (x : Plane) (hx : x ∈ closure Ω) :
      planarCurl z x = fderiv ℝ (planarCurl v) x (u x) + fderiv ℝ (planarCurl u) x (v x) :=
    (hc hx).trans ((stress_curl_closure dom hu hv hdu hdv x hx).trans (add_comm _ _))
  refine ⟨z,hz,he,?_,hd,hf,support_inside ((isClosed_tsupport _).union (isClosed_tsupport _)) ?_⟩
  · rw [← he,realize_leray]
    exact project_mem _
  · intro x hx hs
    have h₁ : x ∉ curlSupport Ω u := fun h => hs (Or.inl h)
    have h₂ : x ∉ curlSupport Ω v := fun h => hs (Or.inr h)
    rw [hf x (subset_closure hx),vanishing dom hx h₁,vanishing dom hx h₂]
    simp

end Planar.Linearised.Wall.Quadratic
