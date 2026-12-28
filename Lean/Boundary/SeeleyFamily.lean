module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.SeeleyData
public import Boundary.WallJet
public import Boundary.PartialSmooth

/-!
# Localization of a family of continuous partial derivatives

In a flattened chart take finite sums of the coordinate derivatives
multiplied by smooth coefficients supported in the chart. The product
and chain rules preserve this class on the open half-plane. Each sum
is continuous and compactly supported on the entire plane.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Seeley
open Set Filter Spatial
open scoped Topology ContDiff

variable {Ω U : Set Plane} {p : List (Fin 2) → Vec → ℝ} {A : Plane → Vec}
  {f : Plane → ℝ}

/-- Smooth local coefficients times the successive derivatives in the
original coordinates, and finite sums of such expressions. -/
inductive LocalTerms (U : Set Plane) (p : List (Fin 2) → Vec → ℝ)
    (A : Plane → Vec) : (Plane → ℝ) → Prop
  | term (l : List (Fin 2)) (b : Plane → ℝ) (hb : ContDiff ℝ ∞ b)
      (hk : HasCompactSupport b) (hs : tsupport b ⊆ U) : LocalTerms U p A (b * (p l ∘ A))
  | add {u v : Plane → ℝ} (hu : LocalTerms U p A u) (hv : LocalTerms U p A v) :
      LocalTerms U p A (u + v)

namespace LocalTerms

theorem continuous_compact (hp : ClassicalFamily Ω p) (ha : ContDiff ℝ ∞ A)
    (hf : LocalTerms U p A f) : Continuous f ∧ HasCompactSupport f := by
  induction hf with
  | term l b hb hk _ => exact ⟨hb.continuous.mul ((hp.1 l).comp ha.continuous),hk.mul_right⟩
  | add _ _ ih jh => exact ⟨ih.1.add jh.1,ih.2.add jh.2⟩

theorem component (ho : IsOpen Ω) (hp : ClassicalFamily Ω p) (ha : ContDiff ℝ ∞ A)
    (hm : ∀ x ∈ U, x.1 < 0 → A x ∈ region Ω) (hf : LocalTerms U p A f) (v : Plane) :
    ∃ g, LocalTerms U p A g ∧ ∀ x : Plane, x.1 < 0 →
      DifferentiableAt ℝ f x ∧ fderiv ℝ f x v = g x := by
  induction hf with
  | add _ _ ih jh =>
    obtain ⟨g,hg,hd⟩ := ih
    obtain ⟨u,hu,he⟩ := jh
    refine ⟨g+u,hg.add hu,fun x hx => ?_⟩
    obtain ⟨h₁,h₂⟩ := hd x hx
    obtain ⟨h₃,h₄⟩ := he x hx
    exact ⟨h₁.add h₃,by rw [fderiv_add h₁ h₃,add_apply,h₂,h₄]; rfl⟩
  | term l b hb hk hs =>
    let d := fun x => fderiv ℝ b x v
    let c := fun (i : Fin 2) x => b x * coordinate i (fderiv ℝ A x v)
    have hd : LocalTerms U p A (d * (p l ∘ A)) :=
      .term l d ((hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
        (hk.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
    have hc (i : Fin 2) : LocalTerms U p A (c i * (p (i::l) ∘ A)) := by
      have hi := (coordinate i).contDiff.comp
        ((ha.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v)))
      exact .term _ _ (hb.mul hi) (hk.mul_right (f' := fun x => coordinate i (fderiv ℝ A x v)))
        (tsupport_mul_subset_left.trans hs)
    refine ⟨_,(hd.add (hc 0)).add (hc 1),fun x hx => ?_⟩
    by_cases hxU : x ∈ U
    · have h₁ := partial_hasFDerivAt (region_open ho) p hp.1 hp.2 l _ (hm x hxU hx)
      have h₂ := h₁.comp x (ha.differentiable (by simp) x).hasFDerivAt
      have h₃ := (hb.differentiable (by simp) x).hasFDerivAt.mul h₂
      refine ⟨h₃.differentiableAt,?_⟩
      rw [h₃.fderiv]
      simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,d,c,add_apply,smul_apply,
        smul_eq_mul,ContinuousLinearMap.comp_apply]
      ring
    · have hb₀ : b =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h => hxU (hs h)
      have h₀ : b * (p l ∘ A) =ᶠ[𝓝 x] 0 :=
        hb₀.mono fun y hy => by simp [show b y = 0 from hy]
      have hd₀ := (hasFDerivAt_const (𝕜 := ℝ) (c := (0:ℝ)) x).congr_of_eventuallyEq h₀
      refine ⟨hd₀.differentiableAt,?_⟩
      simp [hd₀.fderiv,c,d,show b x = 0 from hb₀.self_of_nhds,hb₀.fderiv_eq]

theorem regular (ho : IsOpen Ω) (hp : ClassicalFamily Ω p) (ha : ContDiff ℝ ∞ A)
    (hm : ∀ x ∈ U, x.1 < 0 → A x ∈ region Ω) : Regular {f | LocalTerms U p A f} := by
  refine ⟨fun _ hf => (continuous_compact hp ha hf).1,?_,?_⟩
  · intro f hf
    obtain ⟨hc,hk⟩ := continuous_compact hp ha hf
    exact hk.exists_bound_of_continuous hc
  · intro f hf
    obtain ⟨g,hg,hg'⟩ := component ho hp ha hm hf (1,0)
    obtain ⟨u,hu,hu'⟩ := component ho hp ha hm hf (0,1)
    refine ⟨g,hg,u,hu,fun x hx => (hg' x hx).1.hasFDerivAt.congr_fderiv ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    rw [row_apply,FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ f x) v,
      (hg' x hx).2,(hu' x hx).2]
    simp only [smul_eq_mul]
    ring

end LocalTerms

theorem localized (ho : IsOpen Ω) (hp : ClassicalFamily Ω p) (_hu : IsOpen U)
    {B : Plane → Plane} (hb : ContDiff ℝ ∞ B) (hm : ∀ x ∈ U, x.1 < 0 → B x ∈ Ω)
    {χ : Plane → ℝ} (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hs : tsupport χ ⊆ U) :
    ∃ S : Set (Plane → ℝ), Regular S ∧ (fun x => χ x * p [] (vectorEquiv (B x))) ∈ S := by
  have hv := vectorEquiv.contDiff.comp hb
  have hm' : ∀ x ∈ U, x.1 < 0 → (vectorEquiv ∘ B) x ∈ region Ω :=
    fun x hx h => mem_image_of_mem vectorEquiv (hm x hx h)
  exact ⟨_,LocalTerms.regular ho hp hv hm',LocalTerms.term [] χ hc hk hs⟩

end LocalizedBoundary.Seeley
