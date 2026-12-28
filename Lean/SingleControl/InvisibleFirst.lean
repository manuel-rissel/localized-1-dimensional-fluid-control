module
public import SingleControl.InvisibleModal
public import SingleControl.InvisibleSection

/-! # First variation at rest and exact adjustment for finite observations -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl

variable {c : Arcs Ω Γ} {φ : ℝ → ℝ} {a : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem derivative_range (dom : Domain Ω Γ) (hν : 0 < ν) (hat : a < T)
    (m : DirichletModes Ω) (Z : Scalar Ω) (P : Coeff a T true → X Ω)
    (han : AnalyticOnNhd ℝ P univ)
    (hmode : ∀ (u : space a T true) (i : m.ι),
        ⟪m.e i,curl Ω (fderiv ℝ P 0 (weaken a T true u))⟫_ℝ =
          gain ν T (m.l i) u.val * ⟪m.e i,Z⟫_ℝ) (L : X Ω →L[ℝ] E) :
    LinearMap.range (fderiv ℝ (L ∘ P ∘ weaken a T true) 0).toLinearMap =
      images m (L.comp (reconstruction dom.curl_bijective).toContinuousLinearMap) Z := by
  let W := weaken a T true
  have hd := L.hasFDerivAt.comp (0 : Coeff a T true)
    (han 0 (mem_univ _)).differentiableAt.hasFDerivAt
  have hd' : HasFDerivAt (L ∘ P) (L.comp (fderiv ℝ P 0)) (W 0) := by rw [map_zero]; exact hd
  let D := (curl Ω).comp ((fderiv ℝ P 0).comp W)
  let A := L.comp (reconstruction dom.curl_bijective).toContinuousLinearMap
  have he : (L.comp (fderiv ℝ P 0)).comp W = A.comp D := by
    ext u
    change L _ = L (reconstruction dom.curl_bijective (curl Ω _))
    rw [reconstruction_curl]
    rfl
  have hP := EndpointRank.pullback (A := Coeff a T true) (B := space a T true) (E := E) (P := L ∘ P) (D := L.comp (fderiv ℝ P 0)) W (x := (0 : space a T true)) hd'
  change LinearMap.range (fderiv ℝ ((L ∘ P) ∘ W) (0 : space a T true)).toLinearMap = _
  rw [hP.fderiv,he]
  exact range_eq m hν hat A D Z hmode

omit [FiniteDimensional ℝ E] in
theorem smooth_differentiable {P : Coeff a T true → E}
    (hp : AnalyticOnNhd ℝ P univ) : Differentiable ℝ (P ∘ weaken a T true) := by
  let i := weaken a T true
  intro u
  exact (EndpointRank.pullback (A := Coeff a T true) (B := space a T true)
    (E := E) (P := P) (D := fderiv ℝ P (i u)) i (x := u)
    (hp (i u) (mem_univ _)).differentiableAt.hasFDerivAt).differentiableAt

theorem smooth_inverse {P : Coeff a T true → E}
    (hp : AnalyticOnNhd ℝ P univ) (h0 : P 0 = 0)
    (he : LinearMap.range (fderiv ℝ (P ∘ weaken a T true) 0).toLinearMap = ⊤) :
    ∃ u : E → space a T true, Tendsto u (𝓝 0) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 0, P (weaken a T true (u y)) = y := by
  let i := weaken a T true
  obtain ⟨u,hu,hw⟩ := local_section (A := Coeff a T true) (B := space a T true) (P := P)
    i (x := (0 : space a T true)) (hp (i 0) (mem_univ _)) he
  rw [map_zero,h0] at hu hw
  exact ⟨u,hu,hw⟩

/-- First variation at rest. This holds for every finite-dimensional real
Hilbert observation space, in particular for any Euclidean space. -/
theorem first_variation (dom : Domain Ω Γ) (p : Densities c) (hφ : Inlet.Trace c φ)
    (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    ∃ (Z : Scalar Ω) (P : space a T true → X Ω), HarmonicExtension c φ Z ∧
      P 0 = 0 ∧ (∀ u y, wallEnd p φ ν a T 0 0 u y ↔ P u = y) ∧
      ∀ (m : DirichletModes Ω) (L : X Ω →L[ℝ] E),
        Differentiable ℝ (L ∘ P) ∧
        LinearMap.range (fderiv ℝ (L ∘ P) 0).toLinearMap =
          images m (L.comp (reconstruction dom.curl_bijective).toContinuousLinearMap) Z ∧
        (images m (L.comp (reconstruction dom.curl_bijective).toContinuousLinearMap) Z = ⊤ →
          ∃ u : E → space a T true, Tendsto u (𝓝 0) (𝓝 0) ∧
            ∀ᶠ y in 𝓝 0, L (P (u y)) = y) := by
  obtain ⟨Z,P,hZ,h0,han,hend,hmode⟩ := modal_law dom p hφ hν ha hat
  let i := weaken a T true
  refine ⟨Z,P ∘ i,hZ,by simp [h0],hend,fun m L => ?_⟩
  have he := derivative_range dom hν hat m Z P han (hmode m) L
  have hp : AnalyticOnNhd ℝ (L ∘ P) univ := fun u hu => (L.analyticAt _).comp (han u hu)
  refine ⟨smooth_differentiable hp,he,fun hb => ?_⟩
  exact smooth_inverse hp (by rw [Function.comp_apply,h0,map_zero]) (he.trans hb)

end SingleControl.Invisible
