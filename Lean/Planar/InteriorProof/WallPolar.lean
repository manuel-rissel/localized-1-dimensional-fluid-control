module

public import Planar.InteriorProof.WallFluxDef
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Angular change of variables on the physical domain

Change coordinates first by the conformal map and then by inverse
polar coordinates. The cut along the negative real axis is null.
The signed Jacobian has the correct sign by the Cauchy–Riemann equations.
The real derivative computation adapts Boundary.Conformal (Apache-2.0).
-/

@[expose] public section
noncomputable section
namespace Planar.Interior.Angular
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open LocalizedBoundary.HalfPlane
open scoped Topology ContDiff Real

def disc : Set Plane := plane.symm ⁻¹' Metric.ball (0 : ℂ) 1

def strip : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π

def box : Set Plane := Icc ((0,-π) : Plane) (1,π)

theorem measurable_strip : MeasurableSet strip := measurableSet_Ioo.prod measurableSet_Ioo

theorem strip_restrict : volume.restrict strip = volume.restrict box := by
  unfold box strip
  rw [Icc_prod_eq]
  change (volume.prod volume).restrict (Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π) =
    (volume.prod volume).restrict (Icc (0:ℝ) 1 ×ˢ Icc (-π) π)
  rw [← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Icc,Measure.restrict_congr_set Ioo_ae_eq_Icc]

theorem polar_open : strip ⊆ polarCoord.target :=
  fun _ h => ⟨h.1.1,h.2⟩

theorem polar_in_disc : MapsTo polarCoord.symm strip disc := by
  intro p hp
  change Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm,abs_of_pos hp.1.1]
  exact hp.1.2

theorem polar_image : polarCoord.symm '' strip =ᵐ[volume] disc := by
  have hi : polarCoord.symm '' strip = disc ∩ polarCoord.source := by
    apply Subset.antisymm
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨polar_in_disc hp,polarCoord.map_target (polar_open hp)⟩
    · rintro q ⟨hd,hq⟩
      have ht := polarCoord.map_source hq
      refine ⟨polarCoord q,⟨⟨ht.1,?_⟩,ht.2⟩,polarCoord.left_inv hq⟩
      have hn : ‖plane.symm (polarCoord.symm (polarCoord q))‖ = |(polarCoord q).1| :=
        Complex.norm_polarCoord_symm (polarCoord q)
      rw [polarCoord.left_inv hq,abs_of_pos (show 0 < (polarCoord q).1 from ht.1)] at hn
      rw [← hn]
      exact mem_ball_zero_iff.mp hd
  rw [hi]
  filter_upwards [polarCoord_source_ae_eq_univ] with q hq
  have hm : q ∈ polarCoord.source := hq.symm ▸ (mem_univ q)
  exact propext (and_iff_left hm)

theorem polar_regular : ContDiff ℝ ∞ polarCoord.symm := by
  change ContDiff ℝ ∞ (fun p : Plane => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
  fun_prop

variable {Ω : Set Plane} {F : ℂ → ℂ}

theorem real_bij (hb : BijOn F (Metric.ball 0 1) (plane.symm '' Ω)) :
    BijOn (realChart F) disc Ω := by
  have hs : BijOn plane.symm disc (Metric.ball 0 1) := by
    refine ⟨fun _ h => h,plane.symm.injective.injOn,fun z hz => ⟨plane z,?_,?_⟩⟩
    · change plane.symm (plane z) ∈ Metric.ball (0 : ℂ) 1
      rwa [plane.symm_apply_apply]
    · exact plane.symm_apply_apply _
  have ht : BijOn plane (plane.symm '' Ω) Ω := by
    refine ⟨?_,plane.injective.injOn,fun x hx => ⟨_,mem_image_of_mem plane.symm hx,?_⟩⟩
    · rintro x ⟨y,hy,rfl⟩
      rwa [plane.apply_symm_apply]
    · exact plane.apply_symm_apply _
  exact ht.comp (hb.comp hs)

theorem real_regular (hF : ContDiff ℝ 1 F) : ContDiff ℝ 1 (realChart F) :=
  plane.contDiff.comp (hF.comp plane.symm.contDiff)

theorem real_smooth (hh : DifferentiableOn ℂ F (Metric.ball 0 1)) {q : Plane} (hq : q ∈ disc) :
    ContDiffAt ℝ ∞ (realChart F) q := by
  have hp := ((hh.contDiffOn (n := ∞) Metric.isOpen_ball).contDiffAt
    (Metric.isOpen_ball.mem_nhds (show plane.symm q ∈ Metric.ball (0:ℂ) 1 from hq))).restrict_scalars ℝ
  exact plane.contDiff.contDiffAt.comp q (hp.comp q plane.symm.contDiff.contDiffAt)

theorem real_det_nonneg (hh : DifferentiableOn ℂ F (Metric.ball 0 1)) {q : Plane} (hq : q ∈ disc) :
    0 ≤ (fderiv ℝ (realChart F) q).det := by
  have hd : DifferentiableAt ℂ F (plane.symm q) :=
    (hh _ hq).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
  have hf := plane.hasFDerivAt.comp q
    ((hd.hasFDerivAt.restrictScalars ℝ).comp q plane.symm.hasFDerivAt)
  let D := fderiv ℂ F (plane.symm q)
  have ht : fderiv ℝ (realChart F) q (0,1) =
      Transit.turn (fderiv ℝ (realChart F) q (1,0)) := by
    have h' : fderiv ℝ (realChart F) q = _ := hf.fderiv
    rw [h']
    change plane (D (plane.symm (0,1))) = Transit.turn (plane (D (plane.symm (1,0))))
    have h₁ : plane.symm (1,0) = 1 := by apply plane.injective; simp [plane]
    have h₂ : plane.symm (0,1) = Complex.I := by apply plane.injective; simp [plane]
    rw [h₁,h₂,show D Complex.I = Complex.I • D 1 by rw [← map_smul,smul_eq_mul,mul_one]]
    ext <;> simp [plane,Transit.turn]
  have hdet : (fderiv ℝ (realChart F) q).det = _ := Transit.det_columns _
  rw [hdet,ht]
  simp only [Transit.area,Transit.turn,neg_mul,sub_neg_eq_add,← sq]
  positivity

def chart (F : ℂ → ℂ) : Plane → Plane := realChart F ∘ polarCoord.symm

theorem chart_regular (hF : ContDiff ℝ 1 F) : ContDiff ℝ 1 (chart F) :=
  (real_regular hF).comp (polar_regular.of_le (by simp))

theorem chart_smooth (hh : DifferentiableOn ℂ F (Metric.ball 0 1)) {q : Plane} (hq : q ∈ strip) :
    ContDiffAt ℝ ∞ (chart F) q :=
  (real_smooth hh (polar_in_disc hq)).comp q polar_regular.contDiffAt

theorem chart_det (hF : ContDiff ℝ 1 F) (p : Plane) :
    (fderiv ℝ (chart F) p).det =
      (fderiv ℝ (realChart F) (polarCoord.symm p)).det * p.1 := by
  unfold chart
  rw [fderiv_comp _ ((real_regular hF).differentiable (by simp) _) (hasFDerivAt_polarCoord_symm p).differentiableAt,
    (hasFDerivAt_polarCoord_symm p).fderiv]
  change LinearMap.det ((fderiv ℝ (realChart F) (polarCoord.symm p)).toLinearMap.comp
    (fderivPolarCoordSymm p).toLinearMap) = _
  rw [LinearMap.det_comp]
  exact congrArg ((fderiv ℝ (realChart F) (polarCoord.symm p)).det * ·)
    (det_fderivPolarCoordSymm p)

theorem integral_chart (hF : ContDiff ℝ 1 F) (hh : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hb : BijOn F (Metric.ball 0 1) (plane.symm '' Ω)) (g : Plane → ℝ) :
    (∫ x in Ω, g x) = ∫ q in box, (fderiv ℝ (chart F) q).det * g (chart F q) := by
  have hd : MeasurableSet disc := Metric.isOpen_ball.measurableSet.preimage plane.symm.continuous.measurable
  rw [← (real_bij hb).image_eq,
      integral_image_eq_integral_abs_det_fderiv_smul volume hd
        (fun q _ => ((real_regular hF).differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt)
        (real_bij hb).injOn,
      ← setIntegral_congr_set polar_image,
      integral_image_eq_integral_abs_det_fderiv_smul volume measurable_strip
        (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
        (polarCoord.symm.injOn.mono polar_open),
      ← strip_restrict]
  apply setIntegral_congr_fun measurable_strip
  intro p hp
  dsimp only
  rw [chart_det hF,det_fderivPolarCoordSymm,abs_of_pos hp.1.1,
    abs_of_nonneg (real_det_nonneg hh (polar_in_disc hp))]
  simp only [smul_eq_mul,chart,Function.comp_apply]
  ring

end Planar.Interior.Angular
