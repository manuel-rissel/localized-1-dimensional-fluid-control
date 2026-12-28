module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropIdentity
public import Planar.InteriorProof.PropStress

/-!
# From the local vorticity interactions to the local curl condition

Two interaction differences recover the trace-free Hessian of any smooth
compactly supported test. The distribution calculation then identifies
all local curls with the four vanishing moments. This direction of
Lemma 6.1 suffices for the propagation argument.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.KillingRigidity hiding Plane
open scoped Topology ContDiff
variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

namespace Moments
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)
variable {f g f' g' : Plane → ℝ} {x : Plane}

theorem part_congr (v : Plane) (h : f =ᶠ[𝓝 x] g) : part v f =ᶠ[𝓝 x] part v g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) hy

theorem lap_congr (h : f =ᶠ[𝓝 x] g) : lap f =ᶠ[𝓝 x] lap g :=
  (part_congr _ (part_congr _ h)).add (part_congr _ (part_congr _ h))

theorem bracket_congr (hf : f =ᶠ[𝓝 x] f') (hg : g =ᶠ[𝓝 x] g') :
    bracket f g x = bracket f' g' x := by
  unfold bracket
  rw [(part_congr e₁ hf).eq_of_nhds,(part_congr e₂ hf).eq_of_nhds,
    (part_congr e₁ hg).eq_of_nhds,(part_congr e₂ hg).eq_of_nhds,
    (part_congr e₁ (lap_congr hf)).eq_of_nhds,(part_congr e₂ (lap_congr hf)).eq_of_nhds,
    (part_congr e₁ (lap_congr hg)).eq_of_nhds,(part_congr e₂ (lap_congr hg)).eq_of_nhds]

@[simp] theorem part_zero (v : Plane) : part v 0 = 0 := part_const v 0

@[simp] theorem bracket_zero_left (g : Plane → ℝ) (x : Plane) : bracket 0 g x = 0 := by
  simp [bracket,lap]

/-- A compact linear cutoff can replace the global linear function in
the identity, since both interactions vanish away from the test support. -/
theorem cutoff_identity (hD : IsOpen D) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D) (a b : ℝ) :
    ∃ s : Plane → ℝ, ContDiff ℝ ∞ s ∧ HasCompactSupport s ∧ tsupport s ⊆ D ∧
    ∀ y, bracket (s*f) s y - (1/2 : ℝ) * bracket f (s*s) y =
      2 * (a^2-b^2) * part e₂ (part e₁ f) y -
      2*a*b * (part e₁ (part e₁ f) y - part e₂ (part e₂ f) y) := by
  obtain ⟨V,ho,hV,hVD,hK⟩ := exists_open_between_and_isCompact_closure hc hD hs
  obtain ⟨s,hsm,hsc,hss,he,_⟩ :=
    smooth_restriction hK hD hVD (lin_smooth a b).contDiffOn
  refine ⟨s,hsm,hsc,hss,fun y => ?_⟩
  rw [← linear_identity a b hf]
  by_cases hy : y ∈ tsupport f
  · have h : s =ᶠ[𝓝 y] lin a b := by
      filter_upwards [ho.mem_nhds (hV hy)] with z hz using he (subset_closure hz)
    rw [bracket_congr (h.mul EventuallyEq.rfl) h,bracket_congr EventuallyEq.rfl (h.mul h)]
  · have h : f =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    have hmul (u : Plane → ℝ) : u*f =ᶠ[𝓝 y] 0 := by
      filter_upwards [h] with z hz
      simp [hz]
    rw [bracket_congr (hmul s) EventuallyEq.rfl, bracket_congr (hmul (lin a b)) EventuallyEq.rfl,
      bracket_congr h EventuallyEq.rfl,bracket_congr h EventuallyEq.rfl]
    simp

end Moments

/-- The curl of the polarized local interaction, in smooth stream variables. -/
def PatchInteractions (E : Submodule ℝ (X Ω)) (D : Set Plane) : Prop :=
  ∀ f g : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ D →
    ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ D →
    ∃ v ∈ E, ⇑(curl Ω v) =ᵐ[volume.restrict Ω] Moments.bracket f g

open Moments

theorem PatchInteractions.combination (h : PatchInteractions E D) (hD : IsOpen D)
    (φ : localTests D) (a b : ℝ) :
    ∃ v ∈ E, curl Ω v = (2 * (a^2-b^2)) • testMap Ω D (mixed φ) -
      (2*a*b) • testMap Ω D (Moments.diagonal φ) := by
  let f : Plane → ℝ := (φ : SchwartzMap Plane ℝ)
  have hf : ContDiff ℝ ∞ f := (φ : SchwartzMap Plane ℝ).smooth _
  have hc : HasCompactSupport f := φ.property.1
  have hs : tsupport f ⊆ D := φ.property.2
  obtain ⟨s,hsm,hsc,hss,he⟩ := cutoff_identity hD hf hc hs a b
  obtain ⟨v,hv,hv'⟩ := h (s*f) s (hsm.mul hf) hc.mul_left
    (tsupport_mul_subset_right.trans hs) hsm hsc hss
  obtain ⟨w,hw,hw'⟩ := h f (s*s) hf hc hs (hsm.mul hsm) hsc.mul_left
    (tsupport_mul_subset_left.trans hss)
  refine ⟨v - (1/2 : ℝ) • w,E.sub_mem hv (E.smul_mem _ hw),?_⟩
  rw [map_sub,map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (curl Ω v) ((1/2 : ℝ) • curl Ω w),
    Lp.coeFn_smul (1/2 : ℝ) (curl Ω w),hv',hw',
    Lp.coeFn_sub ((2*(a^2-b^2)) • testMap Ω D (mixed φ))
      ((2*a*b) • testMap Ω D (Moments.diagonal φ)),
    Lp.coeFn_smul (2*(a^2-b^2)) (testMap Ω D (mixed φ)),
    Lp.coeFn_smul (2*a*b) (testMap Ω D (Moments.diagonal φ)),
    testLp_ae Ω (mixed φ),testLp_ae Ω (Moments.diagonal φ)]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  change testMap Ω D (mixed φ) x = _ at h₈
  change testMap Ω D (Moments.diagonal φ) x = _ at h₉
  simp only [h₁,h₅,Pi.sub_apply,h₂,h₆,h₇,Pi.smul_apply,smul_eq_mul,h₃,h₄,h₈,h₉]
  exact he x

theorem PatchInteractions.stresses (h : PatchInteractions E D) (hD : IsOpen D) :
    PatchStresses E D := by
  intro φ
  obtain ⟨v,hv,he⟩ := h.combination hD φ 1 0
  obtain ⟨w,hw,hf⟩ := h.combination hD φ 1 1
  constructor
  · refine ⟨(1/2 : ℝ) • v,E.smul_mem _ hv,?_⟩
    rw [map_smul,he]
    norm_num [smul_smul]
  · refine ⟨(-1/2 : ℝ) • w,E.smul_mem _ hw,?_⟩
    rw [map_smul,hf]
    norm_num [smul_neg,smul_smul]

theorem localCurls_of_interactions (dom : Domain Ω Γ) (hD : IsOpen D)
    (hconn : IsPreconnected D) (hne : D.Nonempty) (hsub : D ⊆ Ω)
    (hc : IsClosed (E : Set (X Ω))) (h : PatchInteractions E D) : LocalCurls E D :=
  localCurls_of_stresses dom hD hconn hne hsub hc (h.stresses hD)

end Planar.Interior
