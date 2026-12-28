module
public import Boundary.Arc
public import Boundary.SmoothCutoff

/-!
# Local coordinates for smooth extension across the wall

Take the defining function as first coordinate and a fixed tangential
projection as second coordinate. Extend the inverse on a smaller compact
neighbourhood of the chart centre. A second cutoff keeps all evaluations
of the local data inside this neighbourhood.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Spatial Filter
open scoped Topology ContDiff

private theorem left_inverse_near {F g : Plane → Plane} {z : Plane}
    (hF : ContDiff ℝ ∞ F) (hd : LinearMap.det (fderiv ℝ F z).toLinearMap ≠ 0)
    (hg : Tendsto g (𝓝 (F z)) (𝓝 z)) (he : ∀ᶠ y in 𝓝 (F z), F (g y) = y) :
    ∀ᶠ x in 𝓝 z, g (F x) = x := by
  let A := (fderiv ℝ F z).toContinuousLinearEquivOfDetNeZero hd
  have hA : HasFDerivAt F (A : Plane →L[ℝ] Plane) z := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ F z from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (hF.differentiable (by simp) z).hasFDerivAt
  have hi := (hF.contDiffAt.hasStrictFDerivAt' hA (by simp)).eventually_left_inverse
  have ht := hF.continuous.tendsto z
  filter_upwards [hi, (hg.comp ht).eventually hi, ht.eventually he] with x h₁ h₂ h₃
  simp only [Function.comp_apply,h₃,h₁] at h₂
  exact h₂.symm

theorem Domain.seeley_chart {Ω Γ : Set Plane} (h : Domain Ω Γ)
    {z : Plane} (hz : z ∈ frontier Ω) :
    ∃ (F B : Plane → Plane) (U : Set Plane) (χ : Plane → ℝ),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ B ∧ IsOpen U ∧
      (∀ x ∈ U, x.1 < 0 → B x ∈ Ω) ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ ∀ᶠ y in 𝓝 z, y ∈ Ω →
        (F y).1 < 0 ∧ B (F y) = y ∧ χ (F y) = 1 := by
  obtain ⟨ρ,hρ,_,hn,hsign⟩ := h.smooth z hz
  let F : Plane → Plane := fun y => (ρ y, Arc.projection (gradient ρ z) y)
  have hf : ContDiff ℝ ∞ F := hρ.prodMk (Arc.projection _).contDiff
  have hd : LinearMap.det (fderiv ℝ F z).toLinearMap ≠ 0 := Arc.coordinate_invertible hρ hn
  obtain ⟨g,he,hi⟩ := Arc.inverse_near hf hd
  have ht : Tendsto g (𝓝 (F z)) (𝓝 z) := by
    simpa only [he] using hi.self_of_nhds.2.continuousAt.tendsto
  have hl := left_inverse_near hf hd ht (hi.mono fun _ hh => hh.1)
  have ha : ∀ᶠ x in 𝓝 (F z), ContDiffAt ℝ ∞ g x ∧ (x.1 < 0 → g x ∈ Ω) := by
    filter_upwards [hi,ht.eventually hsign] with x hx hx'
    have h₁ : ρ (g x) = x.1 := congrArg Prod.fst hx.1
    exact ⟨hx.2,fun h => hx'.mpr (h₁.trans_lt h)⟩
  obtain ⟨V,hV,hvo,hvz⟩ := mem_nhds_iff.mp ha
  have hs : ContDiffOn ℝ ∞ g V := fun _ hx => (hV hx).1.contDiffWithinAt
  obtain ⟨U,huo,huz,huc,huk⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hvo (singleton_subset_iff.mpr hvz)
  obtain ⟨a,ha,_,_,hea,_⟩ := smooth_restriction huk hvo huc hs.fst
  obtain ⟨b,hb,_,_,heb,_⟩ := smooth_restriction huk hvo huc hs.snd
  let B : Plane → Plane := fun x => (a x,b x)
  have hB : EqOn B g U := fun _ hx =>
    Prod.ext (hea (subset_closure hx)) (heb (subset_closure hx))
  obtain ⟨W,hwo,hwz,hwc,hwk⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton huo huz
  obtain ⟨χ,hχ,hk,hsub,heχ,_⟩ := smooth_restriction hwk huo hwc (contDiffOn_const (c := (1:ℝ)))
  refine ⟨F,B,U,χ,hf,ha.prodMk hb,huo,?_,hχ,hk,hsub,?_⟩
  · intro x hx hx'
    rw [hB hx]
    exact (hV (huc (subset_closure hx))).2 hx'
  · have hw := hwo.eventually_mem (singleton_subset_iff.mp hwz)
    filter_upwards [hl,hsign,(hf.continuous.tendsto z).eventually hw] with y hy hρy hyw
    intro hyΩ
    have hyc := subset_closure hyw
    exact ⟨hρy.mp hyΩ,(hB (hwc hyc)).trans hy,heχ hyc⟩

end LocalizedBoundary
