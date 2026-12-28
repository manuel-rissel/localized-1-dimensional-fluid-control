module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallRate
public import Planar.Linearised.WallHodge
public import Planar.Linearised.WallProjection
public import Planar.Linearised.WallStress

/-! # The projected velocity equation in the bounded fluid domain

The curl of the mixed stress determines the actual orthogonal projection.
Reconstructing the strong scalar derivative yields an H¹ derivative.
Its image in L² is the prescribed source minus the projected row
divergence. The same velocity satisfies the oriented Duhamel formula.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open FlowAnalysis.PhysicalStress (divergence stressDivergence mixedStress)
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 850000

def IsStress (Ω : Set Plane) (u v : Plane → Plane) (F : H Ω) : Prop :=
  ∀ᵐ z ∂volume.restrict Ω, F z = WithLp.toLp 2
    ![(stressDivergence (mixedStress u v) z).1,(stressDivergence (mixedStress u v) z).2]

theorem projected_rate (dom : Domain Ω Γ) (u k : Plane → Plane)
    (hu : ContDiff ℝ ∞ u) (hk : ContDiff ℝ ∞ k)
    (hd : ∀ x ∈ Ω, divergence u x = 0)
    (w : Scalar Ω) (f : Smooth) (hf : ⇑w =ᵐ[μΩ] f.val)
    (he : ∀ᵐ z ∂μΩ, curlVelocity dom w z = WithLp.toLp 2 ![(k z).1,(k z).2])
    (R : Scalar Ω) (hR : ∀ᵐ z ∂μΩ, R z =
        fderiv ℝ (planarCurl u) z (k z) + fderiv ℝ f.val z (u z)) :
    ∃ F : H Ω, IsStress Ω u k F ∧ project Ω F = curlVelocity dom R := by
  obtain ⟨hk',hc⟩ := hodge dom w f.val (smooth f).continuous hf k hk he
  obtain ⟨F,hF⟩ := field_of_smooth dom _ (stress_smooth hu hk)
  refine ⟨F,hF,project_smooth dom _ (stress_smooth hu hk) F hF R ?_⟩
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,hR] with z hz h
  have hh : planarCurl k =ᶠ[𝓝 z] f.val :=
    by filter_upwards [dom.isOpen.mem_nhds hz] with y hy using hc hy
  rw [h,stress_curl dom hu hk hd hk' z hz,hh.fderiv_eq]

namespace Operators
variable (A : Operators dom V S)
local notation "J" => reconstruction dom.curl_bijective

def velocitySolution (v : X Ω) (G : C(I,X Ω)) (s : I) (r : ℝ) : X Ω :=
  J (A.solution (curl Ω v) (curlSource G) (s,A.flow.transport.clip r))

theorem velocity_formula (v : X Ω) (G : C(I,X Ω)) (s t : I) :
    A.velocitySolution v G s t = velocity dom A.flow A.N t s v +
      ∫ r in (s:ℝ)..(t:ℝ), velocity dom A.flow A.N t (A.flow.transport.clip r)
        (G (A.flow.transport.clip r)) := by
  rw [velocitySolution,Kernel.clip_eq]
  exact velocity_duhamel dom A.flow A.N v G s t

theorem velocity_initial (v : X Ω) (G : C(I,X Ω)) (s : I) :
    A.velocitySolution v G s s = v := by
  rw [A.velocity_formula,intervalIntegral.integral_same,add_zero,velocity_diagonal]

/-- The forced momentum equation and the Duhamel formula hold for
the same curve in the space of tangent divergence-free H¹ fields. -/
theorem velocity_equation (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (hd : ∀ r ∈ Icc 0 S, ∀ x ∈ Ω, divergence (V r) x = 0)
    (v : X Ω) (G : C(I,X Ω)) (hw : SmoothScalar (curl Ω v)) (hg : SmoothSource (curlSource G))
    (s : I) :
    ∃ (k : ℝ → Plane → Plane) (F : I → H Ω) (L : I → X Ω),
      ContDiffOn ℝ ∞ (Function.uncurry k) (Icc 0 S ×ˢ closure Ω) ∧
      (∀ t : I, ∀ᵐ z ∂μΩ, val Ω (A.velocitySolution v G s t) z =
        WithLp.toLp 2 ![(k t z).1,(k t z).2]) ∧
      (∀ t : I, IsStress Ω (V t) (k t) (F t)) ∧
      (∀ t : I, val Ω (L t) = project Ω (F t)) ∧
      (∀ t : I, HasDerivWithinAt (A.velocitySolution v G s) (G t - L t) (Icc 0 S) t) ∧
      ∀ t : I, HasDerivWithinAt (fun r => val Ω (A.velocitySolution v G s r))
        (val Ω (G t) - project Ω (F t)) (Icc 0 S) t := by
  obtain ⟨f,k,R,hf,he,hk,hc,hd',hr⟩ := A.scalar_rate hv hw hg s
  have hu (t : I) : ContDiff ℝ ∞ (V t) :=
    hv.comp ((contDiff_const (c := (t:ℝ))).prodMk contDiff_id)
  choose F hF hP using fun t : I => projected_rate dom (V t) (k t) (hu t) (hc t)
    (hd _ t.property) _ (f t) (hf t) (he t) (R t) (hr t)
  let L (t : I) := J (R t)
  have hp (t : I) : val Ω (L t) = project Ω (F t) := (hP t).symm
  have hz (t : I) :
      HasDerivWithinAt (A.velocitySolution v G s) (G t - L t) (Icc 0 S) t := by
    have hh := (reconstruction dom.curl_bijective).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (hd' t)
    rw [map_sub] at hh
    have hi : (reconstruction dom.curl_bijective).toContinuousLinearMap (curlSource G t) = G t :=
      reconstruction_curl dom.curl_bijective (G t)
    rw [hi] at hh
    exact hh
  refine ⟨k,F,L,hk,?_,hF,hp,hz,?_⟩
  · intro t
    rw [velocitySolution,Kernel.clip_eq]
    exact he t
  · intro t
    have hh := (val Ω).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (hz t)
    rw [map_sub,hp] at hh
    exact hh

end Operators
end Planar.Linearised.Wall
