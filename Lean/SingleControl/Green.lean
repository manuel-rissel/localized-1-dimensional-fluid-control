module

public import SingleControl.Continuation
public import Planar.InteriorProof.WallFlux

/-! # Green's identity and continuation across the inlet

The zero extension is proved distributionally by applying the full-wall
flux theorem to the Wronskian of the difference and a test function.
-/
@[expose] public noncomputable section
namespace SingleControl.Rigidity
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior FlowAnalysis.PlanarHarmonic
open scoped Topology ContDiff

variable {Ω Γ D : Set Plane} {f v : Plane → ℝ}

private def part (e : Plane) (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x e

private def wr (e : Plane) (f v : Plane → ℝ) (x : Plane) :=
  f x * part e v x - v x * part e f x

private def flux (f v : Plane → ℝ) (x : Plane) : Plane :=
  (wr (1,0) f v x, wr (0,1) f v x)

private theorem smooth_part (hf : ContDiff ℝ ∞ f) (e : Plane) : ContDiff ℝ ∞ (part e f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem smooth_wr (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) (e : Plane) :
    ContDiff ℝ ∞ (wr e f v) :=
  (hf.mul (smooth_part hv e)).sub (hv.mul (smooth_part hf e))

private theorem wr_derivative (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) (e x : Plane) :
    fderiv ℝ (wr e f v) x e =
      f x * fderiv ℝ (part e v) x e - v x * fderiv ℝ (part e f) x e := by
  have hm := ((hf.differentiable (by simp) x).hasFDerivAt.mul
    ((smooth_part hv e).differentiable (by simp) x).hasFDerivAt).sub
    ((hv.differentiable (by simp) x).hasFDerivAt.mul
      ((smooth_part hf e).differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (f * part e v - v * part e f) x e = _
  rw [hm.fderiv]
  simp [part]
  ring

theorem green_div (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) (x : Plane) :
    Green.div (fun y => (f y * fderiv ℝ v y (1,0) - v y * fderiv ℝ f y (1,0),
      f y * fderiv ℝ v y (0,1) - v y * fderiv ℝ f y (0,1))) x =
    f x * coordinateLaplacian v x - v x * coordinateLaplacian f x := by
  have hm := (((smooth_wr hf hv (1,0)).differentiable (by simp) x).hasFDerivAt.prodMk
    ((smooth_wr hf hv (0,1)).differentiable (by simp) x).hasFDerivAt).fderiv
  change Green.div (flux f v) x = _
  unfold Green.div flux
  rw [hm,coordinateLaplacian_eq_directional f x (hf.contDiffAt.of_le (by simp)),
    coordinateLaplacian_eq_directional v x (hv.contDiffAt.of_le (by simp))]
  simp only [ContinuousLinearMap.prod_apply,wr_derivative hf hv]
  unfold part
  ring

/-- The Cauchy data are local. The test function may meet the wall. -/
theorem extension_harmonic (dom : Domain Ω Γ) (hf : ContDiff ℝ ∞ f)
    (hh : ∀ x ∈ Ω ∩ D, coordinateLaplacian f x = 0)
    (hz : ∀ x ∈ frontier Ω ∩ D, f x = 0 ∧ fderiv ℝ f x = 0) :
    WeakHarmonic D (Ω.indicator f) := by
  obtain ⟨G,hG⟩ := wallGeometry_flux dom
  intro v hv _ hs
  have hd : (∫ x in Ω, f x * coordinateLaplacian v x) =
      ∫ x in Ω, Green.div (flux f v) x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
    have he : Green.div (flux f v) x =
        f x * coordinateLaplacian v x - v x * coordinateLaplacian f x := green_div hf hv x
    rw [he]
    by_cases h : x ∈ D
    · rw [hh x ⟨hx,h⟩,mul_zero,sub_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => h (hs h')),zero_mul,sub_zero]
  simp_rw [← Set.indicator_mul_left Ω f (coordinateLaplacian v)]
  rw [integral_indicator dom.isOpen.measurableSet,hd,
    hG (flux f v) ((smooth_wr hf hv (1,0)).prodMk (smooth_wr hf hv (0,1)))]
  have hw (x : Plane) (hx : x ∈ frontier Ω) : flux f v x = 0 := by
    by_cases h : x ∈ D
    · obtain ⟨h₁,h₂⟩ := hz x ⟨hx,h⟩
      simp [flux,wr,part,h₁,h₂]
    · have ht : x ∉ tsupport v := fun h' => h (hs h')
      simp [flux,wr,part,image_eq_zero_of_notMem_tsupport ht,fderiv_of_notMem_tsupport ℝ ht]
  simp [hw _ (G.onWall _),Transit.area]

/-- A smooth function harmonic on the interior and on the fluid side
of a crossing patch is determined by its zero Cauchy data there. The
ambient extension is arbitrary on the far side of the wall. -/
theorem cauchy_zero (dom : Domain Ω Γ) {U E : Set Plane}
    (hu : IsOpen U) (hc : IsPreconnected U) (hi : U ⊆ Ω)
    (hd : IsOpen D) (hcd : IsPreconnected D) (hmeet : (U ∩ D).Nonempty)
    (he : IsOpen E) (hne : E.Nonempty) (hs : E ⊆ D \ Ω)
    (hf : ContDiff ℝ ∞ f)
    (hh : ∀ x ∈ U ∪ (Ω ∩ D), coordinateLaplacian f x = 0)
    (hz : ∀ x ∈ frontier Ω ∩ D, f x = 0 ∧ fderiv ℝ f x = 0) :
    EqOn f 0 U := by
  have h : WeakHarmonic (U ∪ D) (Ω.indicator f) := by
    apply extension_harmonic dom hf
    · rintro x ⟨hx,hu'|hd'⟩
      · exact hh x (.inl hu')
      · exact hh x (.inr ⟨hx,hd'⟩)
    · rintro x ⟨hx,hu'|hd'⟩
      · exact False.elim (hx.2 (dom.isOpen.interior_eq.symm ▸ hi hu'))
      · exact hz x ⟨hx,hd'⟩
  have h₁ := h.unique (hf.continuous.locallyIntegrable.indicator dom.isOpen.measurableSet)
    (hu.union hd) (hc.union' hmeet hcd) he hne
    (fun x hx => Or.inr (hs hx).1) (ae_of_all _ (fun x hx => indicator_of_notMem (hs hx).2 _))
  have hae : f =ᵐ[volume.restrict U] 0 := by
    refine (ae_restrict_iff' hu.measurableSet).mpr ?_
    filter_upwards [h₁] with y hy hyu
    exact (indicator_of_mem (hi hyu) f).symm.trans (hy (.inl hyu))
  exact Measure.eqOn_of_ae_eq hae hf.continuous.continuousOn continuousOn_const
    (by rw [hu.interior_eq]; exact subset_closure)

end SingleControl.Rigidity
