module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropProjection
public import Planar.InteriorProof.PropPunctured

/-!
# Adjoint evolution and cancellation of the nonlocal term

The time orientation is U(t) = E_X(-t).
The nonlocal part of the generator vanishes off the original patch.
A support condition on the local differential operator suffices to
differentiate the sampled polynomial against a fixed test.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

/-- Analytic data of a linearised group. The generator is specified on
tests by its derivative at the identity, without a boundedness assumption
on the differential part. -/
structure VorticityEvolution (Ω D : Set Plane) where
  U : ℝ → Scalar Ω →L[ℝ] Scalar Ω
  zero : ∀ f, U 0 f = f
  add : ∀ t r f, U (t+r) f = U t (U r f)
  joint : Continuous (fun z : ℝ × Scalar Ω => U z.1 z.2)
  transport : Scalar Ω → Scalar Ω
  correction : Scalar Ω → Scalar Ω
  generator : ∀ f ∈ patchTests Ω Ω, HasDerivAt (fun r => U r f)
    (transport f + correction f) 0
  localTransport : ∀ f ∈ patchTests Ω D, transport f ∈ patchTests Ω D
  localCorrection : ∀ f ∈ patchTests Ω Ω,
    ∀ᵐ x ∂volume.restrict Ω, x ∉ D → correction f x = 0

theorem weak_fixed {dom : Domain Ω Γ} (s : Sampling dom D)
    (hD : IsOpen D) (hsub : D ⊆ Ω) (hne : D.Nonempty) {T : Scalar Ω}
    (hlap : ∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∫ x in Ω, T x * planarLap v x) = 0)
    (h : ∀ f ∈ patchTests Ω D, ⟪T,f⟫_ℝ = ⟪s.cut.adjoint T,f⟫_ℝ) :
    T = s.cut.adjoint T := by
  obtain ⟨p,hp⟩ := s.polynomial T
  let _ := dom.simplyConnected
  have hconn : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have he : ∀ᵐ x ∂volume.restrict Ω, x ∈ D → T x = p.eval x := by
    filter_upwards [patch_ae hD hsub h,p.coe_scalar dom] with x hx he hxD
    rw [hx hxD,hp,he]
  have ha := (weak_polynomial dom dom.isOpen hconn Subset.rfl hD hsub hne he hlap).2
  rw [hp]
  exact Lp.ext (ha.trans (p.coe_scalar dom).symm)

namespace VorticityEvolution
variable (e : VorticityEvolution Ω D)

/-- Curl invariance stated as one inclusion for both signs of time. -/
def Invariant (E : Submodule ℝ (X Ω)) : Prop :=
  ∀ t : ℝ, ∀ v ∈ E, ∃ w ∈ E, e.U t (curl Ω v) = curl Ω w

/-- Weakly harmonic representation of the nonlocal functional on the four-dimensional
polynomial space. Regularity follows by weak continuation. -/
def AnalyticResponse : Prop :=
  ∀ p : Four, ∃ T : Scalar Ω,
    (∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∫ x in Ω, T x * planarLap v x) = 0) ∧
    ∀ f ∈ patchTests Ω Ω, ⟪T,f⟫_ℝ =
      ∫ x in Ω, p.eval x * (e.transport f + e.correction f) x

/-- The time-dependent polynomial annihilator is recovered from U(t)*ψ. -/
def evolve (ψ : Scalar Ω) (t : ℝ) := (e.U t).adjoint ψ

theorem evolve_pair (ψ f : Scalar Ω) (t : ℝ) :
    ⟪e.evolve ψ t,f⟫_ℝ = ⟪ψ,e.U t f⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem evolve_zero (ψ : Scalar Ω) : e.evolve ψ 0 = ψ := by
  apply ext_inner_right ℝ
  intro f
  rw [e.evolve_pair,e.zero]

theorem evolve_inverse (ψ : Scalar Ω) (t : ℝ) :
    e.evolve (e.evolve ψ (-t)) t = ψ := by
  apply ext_inner_right ℝ
  intro f
  rw [e.evolve_pair,e.evolve_pair,← e.add,neg_add_cancel,e.zero]

theorem orthogonal (hi : e.Invariant E) {ψ : Scalar Ω} (hψ : CurlOrthogonal E ψ) (t : ℝ) :
    CurlOrthogonal E (e.evolve ψ t) := by
  intro v hv
  obtain ⟨w,hw,he⟩ := hi t v hv
  rw [e.evolve_pair,he,hψ w hw]

theorem derivative (ψ : Scalar Ω) {f : Scalar Ω} (hf : f ∈ patchTests Ω Ω) (t : ℝ) :
    HasDerivAt (fun r => ⟪e.evolve ψ r, f⟫_ℝ)
      ⟪e.evolve ψ t,e.transport f + e.correction f⟫_ℝ t := by
  let L := innerSL ℝ (e.evolve ψ t)
  have h : HasDerivAt (fun h => ⟪e.evolve ψ t, e.U h f⟫_ℝ)
      ⟪e.evolve ψ t,e.transport f + e.correction f⟫_ℝ 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (e.generator f hf)
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [zero_add,e.evolve_pair,e.add,e.zero] using h

theorem correction_pair {u v : Scalar Ω}
    (hu : ∀ᵐ x ∂volume.restrict Ω, x ∈ D → u x = v x)
    {f : Scalar Ω} (hf : f ∈ patchTests Ω Ω) :
    ⟪u,e.correction f⟫_ℝ = ⟪v,e.correction f⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,e.localCorrection f hf] with x hx he
  by_cases h : x ∈ D
  · rw [hx h]
  · simp [he h]

/-- The adjoint source after replacing ψ by its polynomial
in the nonlocal term. -/
theorem decompose (ha : e.AnalyticResponse) (hD : IsOpen D) (hsub : D ⊆ Ω)
    {dom : Domain Ω Γ} (s : Sampling dom D) {u : Scalar Ω}
    (hu : ∀ f ∈ patchTests Ω D, ⟪u,f⟫_ℝ = ⟪s.cut.adjoint u,f⟫_ℝ) :
    ∃ T : Scalar Ω,
      (∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
        (∫ x in Ω, T x * planarLap v x) = 0) ∧
      ∀ f ∈ patchTests Ω Ω, ⟪u,e.transport f + e.correction f⟫_ℝ =
        ⟪u-s.cut.adjoint u,e.transport f⟫_ℝ + ⟪T,f⟫_ℝ := by
  obtain ⟨p,hp⟩ := s.polynomial u
  obtain ⟨T,hT,he⟩ := ha p
  refine ⟨T,hT,?_⟩
  intro f hf
  have hE : ⟪T,f⟫_ℝ = ⟪s.cut.adjoint u,e.transport f + e.correction f⟫_ℝ := by
    rw [he f hf,hp,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [p.coe_scalar dom] with x hx
    rw [Real.inner_apply,hx,mul_comm]
  rw [hE,inner_add_right,inner_add_right,inner_sub_left,
    e.correction_pair (patch_ae hD hsub hu) hf]
  ring

/-- The time derivative of the polynomial is recovered by evaluating
the adjoint identity on local tests. Analytic continuation identifies it throughout Ω. -/
theorem defect_derivative (hi : e.Invariant E) (ha : e.AnalyticResponse)
    (hD : IsOpen D) (hsub : D ⊆ Ω) (hne : D.Nonempty)
    (hl : LocalCurls E D) {dom : Domain Ω Γ} (s : Sampling dom D)
    {ψ : Scalar Ω} (hψ : CurlOrthogonal E ψ)
    {f : Scalar Ω} (hf : f ∈ patchTests Ω Ω) (t : ℝ) :
    HasDerivAt (fun r => ⟪e.evolve ψ r - s.cut.adjoint (e.evolve ψ r),f⟫_ℝ)
      ⟪e.evolve ψ t - s.cut.adjoint (e.evolve ψ t), e.transport f⟫_ℝ t := by
  let u := e.evolve ψ
  have hag (r : ℝ) : ∀ z ∈ patchTests Ω D, ⟪u r,z⟫_ℝ = ⟪s.cut.adjoint (u r),z⟫_ℝ :=
    s.local_agreement hD hsub hne hl (e.orthogonal hi hψ r)
  obtain ⟨T,hT,he⟩ := e.decompose ha hD hsub s (hag t)
  have hloc (z : Scalar Ω) (hz : z ∈ patchTests Ω D) :
      HasDerivAt (fun r => ⟪u r,z⟫_ℝ) ⟪T,z⟫_ℝ t := by
    have hzΩ := patchTests_mono hsub hz
    have hd : HasDerivAt (fun r => ⟪u r,z⟫_ℝ) ⟪u t,e.transport z + e.correction z⟫_ℝ t :=
      e.derivative ψ hzΩ t
    rw [he z hzΩ,inner_sub_left,hag t _ (e.localTransport z hz),sub_self,zero_add] at hd
    exact hd
  have hfix : T = s.cut.adjoint T := by
    apply weak_fixed s hD hsub hne hT
    intro z hz
    have h₁ := hloc z hz
    have h₂ := hloc (s.cut z) (s.test z)
    have heq : (fun r => ⟪u r,z⟫_ℝ) = (fun r => ⟪u r,s.cut z⟫_ℝ) := by
      funext r
      rw [hag r z hz,ContinuousLinearMap.adjoint_inner_left]
    rw [heq] at h₁
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact h₁.unique h₂
  have hfull : HasDerivAt (fun r => ⟪u r,f⟫_ℝ) ⟪u t,e.transport f + e.correction f⟫_ℝ t :=
    e.derivative ψ hf t
  have deriv := hfull.sub (hloc (s.cut f) (s.test f))
  have hpair : ⟪T,s.cut f⟫_ℝ = ⟪T,f⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,← hfix]
  rw [he f hf,hpair,add_sub_cancel_right] at deriv
  simp only [inner_sub_left,ContinuousLinearMap.adjoint_inner_left,u,Pi.sub_def] at deriv ⊢
  exact deriv

end VorticityEvolution
end Planar.Interior
