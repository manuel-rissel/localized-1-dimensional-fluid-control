module
public import SingleControl.ConeFramePeriod
public import SingleControl.PulseWeakPoisson

/-! # Identification of the Cartesian wall functional on all vorticity tests -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
set_option maxHeartbeats 600000

variable {L δ : ℝ} {f : Frame L} {A E Γ : Set Plane} {c : Arcs (interior A) Γ}
  {dom : Domain (interior A) Γ}
variable {θ : ℝ} {p : Densities c} {φ : ℝ → ℝ} {Y : Plane → Plane}
  {m : ℕ} {d : ListData m}

/-- Continuous functional on arbitrary square-integrable vorticities
induced by the tangential velocity trace. -/
def functional {Ω : Set Plane} {c : Arcs Ω Γ} (h : Domain Ω Γ)
    (a : Rough.BoundaryData c) : Scalar Ω →L[ℝ] ℝ :=
  (innerSL ℝ a).comp ((traceMap h c).comp ((tangent Ω).comp
    (reconstruction h.curl_bijective).toContinuousLinearMap))

theorem functional_curl {Ω : Set Plane} {c : Arcs Ω Γ} (h : Domain Ω Γ)
    (a : Rough.BoundaryData c) (z : X Ω) :
    functional h a (curl Ω z) = ⟪a,traceMap h c (tangent Ω z)⟫_ℝ := by
  change ⟪a,traceMap h c (tangent Ω (reconstruction h.curl_bijective (curl Ω z)))⟫_ℝ = _
  rw [reconstruction_curl]

private theorem test_recovery (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    {ξ : Plane → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hw : ∀ x ∈ frontier A, ξ x = 0) :
    ⇑(recover h (tube.laplaceTest (hξ.of_le (by simp)))) =ᵐ[volume.restrict (interior A)]
      turn ∘ gradient ξ := by
  have h₂ : ContDiff ℝ 2 ξ := hξ.of_le (by simp)
  obtain ⟨G,hG,hv⟩ := potential_weak h (tube.laplaceTest h₂)
  have hu : ⇑(potentialMap h (tube.laplaceTest h₂)) =ᵐ[volume.restrict (interior A)] ξ := by
    rw [tube.inverse_test h h₂ hw]
    exact scalar_ae tube.compact h₂.continuous.continuousOn
  have hg := (hG.classical h.isOpen h.bounded hξ hu (laplace_continuous h₂)
    (scalar_ae tube.compact (laplace_continuous h₂).continuousOn)).1
  rw [hv]
  filter_upwards [turnField_ae G,hg] with x hx he using hx.trans (congrArg turn he)

theorem functional_test (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (a : Rough.BoundaryData c) {ξ : Plane → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hw : ∀ x ∈ frontier A, ξ x = 0) :
    functional h a (tube.laplaceTest (hξ.of_le (by simp))) =
      ∫ y in region c, a y * normalDerivative c ξ y := by
  let z := reconstruction h.curl_bijective (tube.laplaceTest
    (show ContDiff ℝ 2 ξ from hξ.of_le (by simp)))
  change ⟪a,traceMap h c (tangent (interior A) z)⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [trace_normal h c z hξ (test_recovery tube h hξ hw)] with y hy
  rw [hy]
  exact real_inner_comm _ _

/-- Exact formula for the continuous response. Its existence and
uniqueness on the full test space use only the trace and the inverse curl. -/
theorem AlignedFrame.functional_iff (r : AlignedFrame f c θ)
    (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (hY : InletFlux p Y) (hφ : SingleControl.Inlet.Trace c φ)
    {j : Fin m} {a : Rough.BoundaryData c} (ha : Generated p φ d j a)
    {D : Scalar (interior A) →L[ℝ] ℝ} :
    WallFunctional tube Y d (fun _ => fullTrace f θ φ) j D ↔ D = functional h a := by
  have ht : WallFunctional tube Y d (fun _ => fullTrace f θ φ) j (functional h a) :=
    fun ξ hξ hw => (functional_test tube h a hξ hw).trans (r.response_eq hY hφ ξ ha).symm
  refine ⟨fun hd => ?_,fun he => he.symm ▸ ht⟩
  apply ContinuousLinearMap.ext
  intro v
  refine (testSpace_dense h.isOpen).induction_on
    (p := fun w => D w = functional h a w) v (isClosed_eq D.continuous
      (functional h a).continuous) ?_
  intro b
  obtain ⟨ξ,hξ,h₀,hb⟩ := tube.test_stream h b
  change D b.val = functional h a b.val
  rw [← hb,hd ξ hξ h₀,ht ξ hξ h₀]

end SingleControl.Cone.Rough
