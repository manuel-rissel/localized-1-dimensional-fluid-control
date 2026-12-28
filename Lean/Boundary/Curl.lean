module

public import Boundary.Equation
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Curl and reconstruction

The curl operator on tangent H¹ jets uses their actual distributional
derivatives. The two geometric inputs to reconstruction are isolated here:
bijectivity of curl and compactness of the inclusion in L². The bounded
inverse theorem then gives the H¹ estimate, and compactness in L² follows
by composition. No circulation coordinates enter this argument.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section

open MeasureTheory Set Filter

namespace LocalizedBoundary.Spatial

/-- Take one scalar component of a vector L² class. -/
def component (Ω : Set Plane) (i : Fin 2) : H Ω →L[ℝ] Scalar Ω :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).compLpL 2 (volume.restrict Ω)

omit spatialPair in
theorem component_ae (Ω : Set Plane) (i : Fin 2) (u : H Ω) :
    ∀ᵐ x ∂volume.restrict Ω, component Ω i u x = u x i :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Vec →L[ℝ] ℝ).coeFn_compLpL u

/-- Evaluate D₁u₂ − D₂u₁ from a jet. -/
def curlJet (Ω : Set Plane) : Jet Ω →L[ℝ] Scalar Ω :=
  (component Ω 1).comp (coord Ω 1) - (component Ω 0).comp (coord Ω 2)

omit spatialPair in
theorem curlJet_ae (Ω : Set Plane) (u : Jet Ω) :
    ∀ᵐ x ∂volume.restrict Ω, curlJet Ω u x = u 1 x 1 - u 2 x 0 := by
  change ∀ᵐ x ∂volume.restrict Ω,
    (component Ω 1 (u 1) - component Ω 0 (u 2) : Scalar Ω) x = u 1 x 1 - u 2 x 0
  filter_upwards [Lp.coeFn_sub (component Ω 1 (u 1)) (component Ω 0 (u 2)),
    component_ae Ω 1 (u 1), component_ae Ω 0 (u 2)] with x h h₁ h₂
  rw [h, Pi.sub_apply, h₁, h₂]

variable {Ω : Set Plane}

omit spatialPair in
theorem isCurl_iff (u : H1 Ω) (ω : Scalar Ω) : IsCurl u ω ↔ curlJet Ω u.val = ω := by
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [curlJet_ae Ω u.val, h] with x hx hy
    exact hx.trans hy.symm
  · rintro rfl
    exact curlJet_ae Ω u.val

/-- The continuous curl from tangent H¹ fields to scalar L² vorticities. -/
def curl (Ω : Set Plane) : X Ω →L[ℝ] Scalar Ω :=
  (curlJet Ω).comp (X Ω).subtypeL

omit spatialPair in
theorem curl_agrees (u : X Ω) (ω : Scalar Ω) :
    IsCurl (Ω := Ω) ⟨u.val, u.property.1⟩ ω ↔ curl Ω u = ω :=
  isCurl_iff _ _

/-- Given bijectivity of the Dirichlet stream-function correspondence,
the inverse is automatically continuous for the full H¹ norm. -/
def reconstruction (hc : Function.Bijective (curl Ω)) : Scalar Ω ≃L[ℝ] X Ω :=
  (ContinuousLinearEquiv.ofBijective (curl Ω) (LinearMap.ker_eq_bot.mpr hc.1)
    (LinearMap.range_eq_top.mpr hc.2)).symm

omit spatialPair in
@[simp] theorem curl_reconstruction (hc : Function.Bijective (curl Ω)) (ω : Scalar Ω) :
    curl Ω (reconstruction hc ω) = ω :=
  (reconstruction hc).symm_apply_apply ω

omit spatialPair in
@[simp] theorem reconstruction_curl (hc : Function.Bijective (curl Ω)) (u : X Ω) :
    reconstruction hc (curl Ω u) = u :=
  (reconstruction hc).apply_symm_apply u

omit spatialPair in
theorem compact_reconstruction (hc : Function.Bijective (curl Ω))
    (hj : IsCompactOperator (val Ω)) :
    IsCompactOperator ((val Ω).comp (reconstruction hc).toContinuousLinearMap) :=
  hj.comp_clm (reconstruction hc).toContinuousLinearMap

omit spatialPair in
theorem dense_reconstruction (hc : Function.Bijective (curl Ω))
    (D : Submodule ℝ (Scalar Ω)) (hd : DenseRange D.subtypeL) :
    DenseRange ((reconstruction hc).toContinuousLinearMap.comp D.subtypeL) :=
  (reconstruction hc).surjective.denseRange.comp hd (reconstruction hc).continuous

/-- Whenever both controls vanish, the velocity is recovered from its curl. -/
theorem Solution.reconstruct {Γ : Set Plane} {c : Chart Ω Γ} {ν b : ℝ}
    {F : ℝ → H Ω} {α β : ℝ → ℝ} (s : Solution c ν b F α β)
    (hc : Function.Bijective (Spatial.curl Ω)) {t : ℝ} (ht : t ∈ Ioc 0 b)
    (ha : α t = 0) (hd : β t = 0) :
    val Ω (reconstruction hc (s.ω t)) = s.U t := by
  have hn := s.normal t ⟨ht.1.le, ht.2⟩
  rw [ha, hd, normalTrace_zero_iff, ← s.value t ht] at hn
  let z : X Ω := ⟨(s.u t).val, (s.u t).property, hn⟩
  have hz : Spatial.curl Ω z = s.ω t := (isCurl_iff _ _).mp (s.curl t ht)
  rw [← hz, reconstruction_curl]
  exact s.value t ht

end LocalizedBoundary.Spatial
