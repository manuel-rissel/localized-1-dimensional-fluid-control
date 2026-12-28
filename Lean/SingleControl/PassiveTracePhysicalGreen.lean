module
public import SingleControl.PassiveTracePhysicalBand
public import SingleControl.CalibrationFunctional

/-! # Arclength integration by parts on each chart -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough
open scoped ContDiff Topology InnerProductSpace

variable {A E Γ : Set Plane} {L δ θ T : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ}
  {φ ψ : Plane → ℝ} {u g : Flow}


open Planar.WallData (read read_ae)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)

theorem band_functional (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hφ : EqOn φ 0 (complement f θ)) {p : Wall L}
    (hp : ⇑p =ᵐ[volume.restrict (Ico (0:ℝ) L)] φ ∘ f.point)
    {q : Cone.Rough.BoundaryData (arcs tube dom θ)}
    (hq : ⇑q =ᵐ[Cone.Inlet.ds (arcs tube dom θ)] bandValue f θ φ) :
    wallLoad tube dom p = functional (domain_whole_wall dom) q := by
  apply ContinuousLinearMap.ext
  intro v
  refine (testSpace_dense dom.isOpen).induction_on
    (p := fun w => wallLoad tube dom p w = functional (domain_whole_wall dom) q w) v
    (isClosed_eq (wallLoad tube dom p).continuous (functional (domain_whole_wall dom) q).continuous) ?_
  intro b
  obtain ⟨ξ,hξ,hw,hb⟩ := tube.test_stream dom b
  change wallLoad tube dom p b.val = functional (domain_whole_wall dom) q b.val
  have he := Calibration.physical_trace (arcs_align tube dom θ) tube (domain_whole_wall dom)
    (band_off f θ φ) hq hξ hw
  rw [← hb,wallLoad_test tube dom p hξ hw,← he,band_periodic hφ]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [hx]

theorem change_region {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω Γ Δ : Set Plane} (dom : Domain Ω Γ) (h : Domain Ω Δ) {u : Plane → X}
    (hu : Continuous u) : read dom hu = read h hu :=
  Lp.ext ((read_ae dom hu).trans (read_ae h hu).symm)

theorem band_pair (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hg : ContDiff ℝ ∞ φ) (hφ : EqOn φ 0 (complement f θ)) {p : Wall L}
    (hp : ⇑p =ᵐ[volume.restrict (Ico (0:ℝ) L)] φ ∘ f.point)
    (w : X (interior A)) :
    wallLoad tube dom p (curl (interior A) w) =
      ⟪val (interior A) w,turnField (interior A) (read dom (smooth_gradient hg).continuous)⟫_ℝ
        + ⟪curl (interior A) w, read dom hg.continuous⟫_ℝ := by
  obtain ⟨q,he,hq⟩ := band_signal tube dom hg.continuous hφ
  have h := smooth_green (domain_whole_wall dom) hg (band_on_wall tube dom hφ) he
  rw [band_functional tube dom hφ hp hq,functional_curl,
    change_region dom (domain_whole_wall dom) (smooth_gradient hg).continuous,
    change_region dom (domain_whole_wall dom) hg.continuous]
  exact (h.pair (domain_whole_wall dom) w).symm

end SingleControl.PassiveTrace
