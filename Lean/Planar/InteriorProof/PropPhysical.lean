module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropResponse
public import Boundary.ClassicalPoisson

/-!
# Adjoint response for physical transport

Integration by parts transfers the derivative in the transport generator
to the product of the polynomial and velocity. It gives a bounded linear
functional on the full scalar space, without a bound on the generator.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane}

namespace Moments
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

def transposed (u : Plane → ℝ) (p : Four) :=
  part e₁ (p.eval * part e₂ u) - part e₂ (p.eval * part e₁ u)

theorem four_smooth (p : Four) : ContDiff ℝ ∞ p.eval := by
  unfold Four.eval Profile.sq
  fun_prop

theorem transposed_smooth {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (p : Four) :
    ContDiff ℝ ∞ (transposed u p) :=
  (part_smooth e₁ ((four_smooth p).mul (part_smooth e₂ hu))).sub
    (part_smooth e₂ ((four_smooth p).mul (part_smooth e₁ hu)))

theorem transport_ibp (dom : Domain Ω Γ) {u v : Plane → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ Ω) (p : Four) :
    (∫ x in Ω, p.eval x * fderiv ℝ v x (Extension.field u x)) =
      ∫ x in Ω, v x * transposed u p x := by
  let a := p.eval * part e₂ u
  let b := p.eval * part e₁ u
  have ha : ContDiff ℝ ∞ a := (four_smooth p).mul (part_smooth _ hu)
  have hb : ContDiff ℝ ∞ b := (four_smooth p).mul (part_smooth _ hu)
  have I {w : Plane → ℝ} (h : Continuous w) : IntegrableOn w Ω :=
    (h.continuousOn.integrableOn_compact dom.bounded.isCompact_closure).mono_set subset_closure
  have h₁ (x : Plane) : p.eval x * fderiv ℝ v x (Extension.field u x) =
      part e₂ v x * b x - part e₁ v x * a x := by
    rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates]
    simp only [a,b,Pi.mul_apply,Extension.field,part,smul_eq_mul]
    ring
  have h₂ (x : Plane) : v x * transposed u p x =
      v x * part e₁ a x - v x * part e₂ b x := mul_sub _ _ _
  simp_rw [h₁,h₂]
  rw [integral_sub (I (w := fun x => part e₂ v x * b x) ((part_smooth e₂ hv).continuous.mul hb.continuous))
       (I (w := fun x => part e₁ v x * a x) ((part_smooth e₁ hv).continuous.mul ha.continuous)),
    integral_sub (I (w := fun x => v x * part e₁ a x) (hv.continuous.mul (part_smooth e₁ ha).continuous))
       (I (w := fun x => v x * part e₂ b x) (hv.continuous.mul (part_smooth e₂ hb).continuous))]
  unfold part
  rw [interior_ibp hv hc hs ha e₁,interior_ibp hv hc hs hb e₂]
  ring

end Moments

namespace VorticityEvolution

theorem analyticResponse_of_transport (e : VorticityEvolution Ω D)
    (dom : Domain Ω Γ) {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (ht : ∀ f ∈ patchTests Ω Ω, ∀ v, Represents f v →
      ⇑(e.transport f) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ v x (Extension.field u x))
    (C : Scalar Ω →L[ℝ] Scalar Ω) (hC : ∀ f ∈ patchTests Ω Ω, e.correction f = C f)
    (h : ∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      ∀ f : Scalar Ω, ⇑f =ᵐ[volume.restrict Ω] planarLap v →
        ⇑(e.transport f + e.correction f) =ᵐ[volume.restrict Ω] Moments.bracket v u) :
    e.AnalyticResponse := by
  apply e.analyticResponse_of_laplacians dom.isOpen hu h
  intro p
  have hm : MemLp (Moments.transposed u p) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm
      (Moments.transposed_smooth hu p).continuous.aestronglyMeasurable).mpr
      ((((Moments.transposed_smooth hu p).continuous.norm.pow 2).continuousOn.integrableOn_compact
        dom.bounded.isCompact_closure).mono_set subset_closure)
  let b : Scalar Ω := hm.toLp _
  refine ⟨innerSL ℝ b + (innerSL ℝ (p.scalar dom)).comp C,?_⟩
  intro f hf
  obtain ⟨v,hv,hs⟩ := hf
  have he : ⟪p.scalar dom,e.transport f⟫_ℝ = ⟪b,f⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) ((Moments.transport_ibp dom hu hv.1 hv.2.1 hs p).trans
      (integral_congr_ae ?_))
    · filter_upwards [p.coe_scalar dom, ht f ⟨v,hv,hs⟩ v hv] with x hx hy
      rw [Real.inner_apply,hx,hy,mul_comm]
    · filter_upwards [hv.2.2.2,show ⇑b =ᵐ[volume.restrict Ω] Moments.transposed u p from
        hm.coeFn_toLp] with x hx hy
      rw [Real.inner_apply,hx,hy,mul_comm]
  change ⟪b,f⟫_ℝ + ⟪p.scalar dom,C f⟫_ℝ = _
  rw [← he,← hC f ⟨v,hv,hs⟩,← inner_add_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p.coe_scalar dom] with x hx
  rw [Real.inner_apply,hx,mul_comm]

theorem analyticResponse_physical (e : VorticityEvolution Ω D)
    (dom : Domain Ω Γ) {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (ht : ∀ f ∈ patchTests Ω Ω, ∀ v, Represents f v →
      ⇑(e.transport f) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ v x (Extension.field u x))
    (C : Scalar Ω →L[ℝ] Scalar Ω) (hC : ∀ f ∈ patchTests Ω Ω, e.correction f = C f)
    (hcorr : ∀ f ∈ patchTests Ω Ω,
      ⇑(e.correction f) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ (planarLap u) x
        (vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective f) x))) :
    e.AnalyticResponse := by
  apply e.analyticResponse_of_transport dom hu ht C hC
  intro v hv hc hs f hf
  have hs' := (planarLap_support v).trans hs
  have hr : Represents f (planarLap v) :=
    ⟨planarLap_smooth hv,hc.of_isClosed_subset (isClosed_tsupport _) (planarLap_support v),
      hs',hf.symm⟩
  have hm : f ∈ patchTests Ω Ω := ⟨_,hr,hs'⟩
  have hw (x : Plane) (hx : x ∈ frontier Ω) : v x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx.2 (dom.isOpen.interior_eq.symm ▸ hs h))
  have hl {w : Plane → ℝ} (h : ContDiff ℝ ∞ w) : planarLap w = Moments.lap w := by
    rw [← coordinate_eq_planarLap]
    funext x
    exact FlowAnalysis.PlanarHarmonic.coordinateLaplacian_eq_directional w x
      ((h.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt)
  filter_upwards [Lp.coeFn_add (e.transport f) (e.correction f),ht f hm _ hr,
      hcorr f hm,laplace_reconstruction dom hv hw hf] with x hx ha hb hy
  have he : vectorEquiv.symm ((turn ∘ gradient v) x) = Extension.field v x := by
    simp [vectorEquiv_symm_apply,Extension.field]
  rw [hx,Pi.add_apply,ha,hb,hy,he,hl hu,hl hv,
    FlowAnalysis.PhysicalStress.clm_apply_coordinates,
    FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ (Moments.lap u) x)]
  simp only [Extension.field,Moments.bracket,Moments.part,smul_eq_mul]
  ring

end VorticityEvolution
end Planar.Interior
