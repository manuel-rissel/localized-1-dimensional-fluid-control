module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropAdjoint
public import Planar.InteriorProof.PropEquivalence

/-!
# Harmonicity of the adjoint response in the nonlocal functional

One factor of the polarized vorticity interaction has compact support
in Ω. Cutting off the other factor preserves the interaction and reduces
the four moment identities to compact stresses. Consequently the response
tested on Laplacians is zero.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.KillingRigidity hiding Plane
open scoped Topology ContDiff InnerProductSpace

variable {Ω D : Set Plane}

namespace Moments

theorem bracket_test {u v : Plane → ℝ} (ho : IsOpen Ω) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ω) :
    ∃ z : localTests Ω, (∀ x, (z : SchwartzMap Plane ℝ) x = bracket v u x) ∧
      ∀ p, polynomialFunctional p Ω z = 0 := by
  obtain ⟨V,hvo,hvV,hVΩ,hK⟩ := exists_open_between_and_isCompact_closure hc ho hs
  obtain ⟨s,hsm,hsc,hss,he,_⟩ := smooth_restriction hK ho hVΩ hu.contDiffOn
  have heq (x : Plane) : bracket v s x = bracket v u x := by
    by_cases hx : x ∈ tsupport v
    · have h : s =ᶠ[𝓝 x] u := by
        filter_upwards [hvo.mem_nhds (hvV hx)] with y hy using he (subset_closure hy)
      exact bracket_congr EventuallyEq.rfl h
    · have hz : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      rw [bracket_congr hz EventuallyEq.rfl,bracket_congr hz EventuallyEq.rfl]
      simp
  obtain ⟨a,ha,ha'⟩ := stress_test (f := v+s) (hv.add hsm) (hc.add hsc)
    ((tsupport_add v s).trans (union_subset hs hss))
  obtain ⟨b,hb,hb'⟩ := stress_test hv hc hs
  obtain ⟨c,hc₁,hc'⟩ := stress_test hsm hsc hss
  refine ⟨a-b-c, ?_, fun p => by rw [map_sub,map_sub,ha',hb',hc',sub_zero,sub_zero]⟩
  intro x
  change (a : SchwartzMap Plane ℝ) x - (b : SchwartzMap Plane ℝ) x -
    (c : SchwartzMap Plane ℝ) x = _
  rw [ha,hb,hc₁,self_polarization hv hsm,heq]

theorem integral_interaction {u v : Plane → ℝ} (ho : IsOpen Ω) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ω) (p : Four) :
    (∫ x in Ω, p.eval x * bracket v u x) = 0 := by
  obtain ⟨z,hz,hp⟩ := bracket_test ho hu hv hc hs
  refine Eq.trans ?_ ((test_polynomial_integral (Ω := Ω) Subset.rfl z p).trans (hp p))
  apply integral_congr_ae
  filter_upwards [testLp_ae Ω z] with x hx
  exact congrArg (p.eval x * ·) ((hz x).symm.trans hx.symm)

end Moments

namespace VorticityEvolution

theorem analyticResponse_of_laplacians (e : VorticityEvolution Ω D) (ho : IsOpen Ω)
    {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      ∀ f : Scalar Ω, ⇑f =ᵐ[volume.restrict Ω] planarLap v →
        ⇑(e.transport f + e.correction f) =ᵐ[volume.restrict Ω] Moments.bracket v u)
    (hrep : ∀ p : Four, ∃ A : Scalar Ω →L[ℝ] ℝ, ∀ f ∈ patchTests Ω Ω,
      A f = ∫ x in Ω, p.eval x * (e.transport f + e.correction f) x) :
    e.AnalyticResponse := by
  intro p
  obtain ⟨A,hA⟩ := hrep p
  let T := (InnerProductSpace.toDual ℝ (Scalar Ω)).symm A
  have he (f : Scalar Ω) (hf : f ∈ patchTests Ω Ω) :
      ⟪T,f⟫_ℝ = ∫ x in Ω, p.eval x * (e.transport f + e.correction f) x := by
    rw [← hA f hf]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨T,?_,he⟩
  intro v hv hc hs
  have hK : HasCompactSupport (planarLap v) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (planarLap_support v)
  have hm : MemLp (planarLap v) 2 (volume.restrict Ω) :=
    (planarLap_smooth hv).continuous.memLp_of_hasCompactSupport hK
  let f : Scalar Ω := hm.toLp _
  have hf : f ∈ patchTests Ω Ω :=
    ⟨_,⟨planarLap_smooth hv,hK,(planarLap_support v).trans hs,hm.coeFn_toLp.symm⟩,
      (planarLap_support v).trans hs⟩
  calc
    _ = ⟪T,f⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [show ⇑f =ᵐ[volume.restrict Ω] planarLap v from hm.coeFn_toLp] with x hx
      rw [Real.inner_apply,hx,mul_comm]
    _ = ∫ x in Ω, p.eval x * Moments.bracket v u x := by
      rw [he f hf]
      apply integral_congr_ae
      filter_upwards [h v hv hc hs f hm.coeFn_toLp] with x hx
      rw [hx]
    _ = 0 := Moments.integral_interaction ho hu hv hc hs p

end VorticityEvolution
end Planar.Interior
