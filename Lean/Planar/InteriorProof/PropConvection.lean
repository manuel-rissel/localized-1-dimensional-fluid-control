module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropInteraction

/-!
# The local self-interaction criterion

In stream variables the curl of convection in (4.7) is the directional
derivative of Δf along J∇f. Polarising and applying the two localized
identities yields the local curl condition used by the polynomial characterization of curl annihilators.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

namespace Moments

def selfCurl (f : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ (lap f) x (Extension.field f x)

theorem selfCurl_eq (f : Plane → ℝ) (x : Plane) :
    selfCurl f x = part (1,0) f x * part (0,1) (lap f) x -
      part (0,1) f x * part (1,0) (lap f) x := by
  rw [selfCurl,FlowAnalysis.PhysicalStress.clm_apply_coordinates]
  simp only [part,Extension.field,smul_eq_mul]
  ring

theorem lap_add {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap (f+g) = lap f + lap g := by
  unfold lap
  rw [part_add _ hf hg,part_add _ hf hg,part_add _ (part_smooth _ hf) (part_smooth _ hg),
    part_add _ (part_smooth _ hf) (part_smooth _ hg),add_add_add_comm]

theorem self_polarization {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : Plane) :
    selfCurl (f+g) x - selfCurl f x - selfCurl g x = bracket f g x := by
  rw [selfCurl_eq,selfCurl_eq,selfCurl_eq,lap_add hf hg]
  simp only [bracket,part_add _ hf hg,part_add _ (lap_smooth hf) (lap_smooth hg),Pi.add_apply]
  ring

end Moments

/-- The local saturation input in smooth stream coordinates. -/
def PatchConvections (E : Submodule ℝ (X Ω)) (D : Set Plane) : Prop :=
  ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ D →
    ∃ v ∈ E, ⇑(curl Ω v) =ᵐ[volume.restrict Ω] Moments.selfCurl f

theorem PatchConvections.interactions (h : PatchConvections E D) : PatchInteractions E D := by
  intro f g hf hfc hfs hg hgc hgs
  obtain ⟨u,hu,hu'⟩ := h (f+g) (hf.add hg) (hfc.add hgc)
    ((tsupport_add f g).trans (union_subset hfs hgs))
  obtain ⟨v,hv,hv'⟩ := h f hf hfc hfs
  obtain ⟨w,hw,hw'⟩ := h g hg hgc hgs
  refine ⟨u-v-w,E.sub_mem (E.sub_mem hu hv) hw,?_⟩
  rw [map_sub,map_sub]
  filter_upwards [Lp.coeFn_sub (curl Ω u - curl Ω v) (curl Ω w),
    Lp.coeFn_sub (curl Ω u) (curl Ω v),hu',hv',hw'] with x h₁ h₂ h₃ h₄ h₅
  simp only [h₁,h₂,Pi.sub_apply,h₃,h₄,h₅]
  exact Moments.self_polarization hf hg x

/-- The direction of Lemma 6.1 needed for the local curl condition. -/
theorem localCurls_of_convections (dom : Domain Ω Γ) (hD : IsOpen D)
    (hconn : IsPreconnected D) (hne : D.Nonempty) (hsub : D ⊆ Ω)
    (hc : IsClosed (E : Set (X Ω))) (h : PatchConvections E D) : LocalCurls E D :=
  localCurls_of_interactions dom hD hconn hne hsub hc h.interactions

end Planar.Interior
