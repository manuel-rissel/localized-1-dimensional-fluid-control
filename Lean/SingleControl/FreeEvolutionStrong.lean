module
public import SingleControl.FreeEvolutionPaths
public import SingleControl.VariableLimits
import Boundary.FastFlux

/-! # Strong continuity including the initial time -/

@[expose] public noncomputable section
namespace SingleControl.FreeEvolution
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
open Planar.FreeControl
open SingleControl.Reset (Drive)
variable {Ω Γ : Set Plane} {ν T R d s t b l L K : ℝ}
  {x y : H Ω} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem curl_reduced (dom : Domain Ω Γ) (hT : 0 ≤ T) {v : X Ω}
    {a : EnergyVelocity Ω ν T (val Ω v) F} (r : CurlPath a) :
    Reduced dom ν T 0 (fun t => turnField Ω (F t)) (curl Ω v) r.z r.G := by
  have he : (fun t => curlFlux ν (a.w t) (r.G t) (F t)) =ᵐ[τ]
      reducedFlux dom ν 0 (fun t => turnField Ω (F t)) r.z r.G := by
    filter_upwards [r.agrees] with t ht
    simp only [reducedFlux,curlFlux,ht,reconstruction_curl,Pi.zero_apply,
      zero_apply,add_zero]
  exact ⟨(r.value 0 ⟨le_rfl,hT⟩ v a.initial.symm).symm,r.continuous,r.gradient,
    r.dissipation,r.flux.ae_eq he,r.equation.congr_flux he⟩

theorem drive_limit {P : Type} [TopologicalSpace P] {p : P} {f : P → Drive Ω T}
    (hf : Continuous f) :
    L2limit T (𝓝 p) (fun q => ⇑(f q)) (f p) := by
  have h := (tendsto_iff_dist_tendsto_zero.mp (hf.tendsto p)).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  exact h.congr fun q => TorusEvolution.dist_sq (f q) (f p)

/-- In V the initial trace is strong. Both the initial velocity and the
physical force vary, and viscosity may vary through any positive values. -/
theorem strong_family (dom : Domain Ω Γ) (hT : 0 < T)
    {P : Type} [TopologicalSpace P] {v : P → ℝ} {x : P → X Ω} {f : P → Drive Ω T}
    (hv : Continuous v) (hp : ∀ p, 0 < v p) (hx : Continuous x) (hf : Continuous f) :
    ∃ U : C(P,History (X Ω) T), ∀ p,
      ∃ a : EnergyVelocity Ω (v p) T (val Ω (x p)) (f p),
        Nonempty (CurlPath a) ∧ ∀ t : Icc (0:ℝ) T, val Ω (U p t) = a.U t := by
  let a (p : P) := Classical.choice (dom.exists_energy_velocity hT (hp p) _
    (val_mem Ω (x p)) _ (Lp.memLp (f p)))
  let r (p : P) := Classical.choice (dom.strong_evolution (hp p) T hT (x p) _ (Lp.memLp (f p)) (a p))
  let J := reconstruction dom.curl_bijective
  let U (p : P) : History (X Ω) T := ⟨fun t => J ((r p).z t),
    J.continuous.comp (continuousOn_iff_continuous_domRestrict.mp (r p).continuous)⟩
  have he (p : P) := curl_reduced dom hT.le (r p)
  have hc : Continuous U := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h₀ : TendstoUniformlyOn (fun _ : P => (0 : ℝ → Scalar Ω →L[ℝ] H Ω))
        0 (𝓝 p) (Icc 0 T) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact Eventually.of_forall fun _ _ _ => (dist_self _).trans_lt hε
    have hu := (Reduced.vary (hv.tendsto p) (he p) (hp p) hT.le he continuousOn_const
      (fun _ => continuousOn_const) ((turnField Ω).comp_memLp' (Lp.memLp (f p)))
      (fun q => (turnField Ω).comp_memLp' (Lp.memLp (f q)))
      (((curl Ω).continuous.comp hx).tendsto p) h₀ (drive_limit hf).turn).1
    have hj := J.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn hu
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hj)
  refine ⟨⟨U,hc⟩,fun p => ⟨a p,⟨r p⟩,?_⟩⟩
  intro t
  obtain ⟨y,hy⟩ := (r p).strong _ t.property
  change val Ω (reconstruction dom.curl_bijective ((r p).z t)) = _
  rw [← (r p).value _ t.property y hy,reconstruction_curl,hy]

end SingleControl.FreeEvolution
