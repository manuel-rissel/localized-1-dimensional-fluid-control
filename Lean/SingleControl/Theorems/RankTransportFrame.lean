module

public import SingleControl.Theorems.RankTransportPullback

/-! # The source of a linearly evolving periodic scalar in particle coordinates -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter FlowAnalysis ControlFoundations
open TorusFourier PhysicalPhaseSpace
open RealSmoothSobolev hiding smoothImage
open AdjointScalar (scalars encode curl velocity velocity_div)
open DistributionScalarGroup (U U_zero U_add U_inv U_bound U_velocity scalar_generator)
open DistributionCancel (transport transport_lie)
open Counting (periodicL2 smoothImage periodicVorticities periodic_smooth)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {Y : SmoothField} {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}
  {ω : Set Torus} {q : ℝ → scalars} {t : ℝ}

open AdjointPush (push field push_tsupport)
open FlowSobolevGroup (pullback smoothPullback pullback_ofSmooth)
open FlowSobolevGenerator (smoothGenerator)

private theorem shifted {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ℝ → X →L[ℝ] X} (hp : Continuous (fun z : ℝ × X => P z.1 z.2)) (t : ℝ) :
    Continuous (fun z : ℝ × X => P (z.1-t) z.2) :=
  hp.comp (show Continuous (fun z : ℝ × X => (z.1-t,z.2)) from
    (continuous_fst.sub continuous_const).prodMk continuous_snd)

private theorem cancel (Y : SmoothField) (p : scalars) (P : Space 0 →L[ℝ] Space 0) :
    P (ofSmooth 0 (encode (transport Y p))) + P (ofSmooth 0 (encode (scalarRate Y p))) =
      -P (ofSmooth 0 (encode (transport (velocity p) (curl Y)))) := by
  let L := P.toLinearMap.comp ((ofSmooth 0).comp encode)
  have he : transport Y p + scalarRate Y p =
      -transport (velocity p) (curl Y) := by unfold scalarRate; abel
  exact (map_add L _ _).symm.trans ((congrArg L he).trans (map_neg L _))

private theorem frame_image (hY : Y ∈ solenoidalFields) {f : ℝ → scalars} {p : scalars}
    {t r : ℝ}
    (hh : HasDerivAt
      (fun a => pullback (field Y) (field_div hY) 0 (a-t) (ofSmooth 0 (encode (f a))))
      (-pullback (field Y) (field_div hY) 0 (r-t) (ofSmooth 0 (encode p))) r) :
    HasDerivAt (fun a => smoothImage (advect hY (a-t) (f a)))
      (-smoothImage (advect hY (r-t) p)) r := by
  simp only [pullback_ofSmooth,advect_encode hY] at hh
  rw [hasDerivAt_iff_tendsto] at hh ⊢
  exact hh

/-- The initial support and the source transported to a prescribed final
time are the only terms that remain in the moving frame. -/
theorem frame_derivative (hY : Y ∈ solenoidalFields) (p : scalars) (t r : ℝ) :
    HasDerivAt (fun a => smoothImage (advect hY (a-t) (U Y hY a p)))
      (-smoothImage (advect hY (r-t)
        (transport (velocity (U Y hY r p)) (curl Y)))) r := by
  let P := pullback (field Y) (field_div hY) 0
  let f := fun a => U Y hY a p
  let b := fun a => ofSmooth 0 (encode (f a))
  have hp : Continuous (fun z : ℝ × Space 0 => P (z.1-t) z.2) :=
    shifted (P := P) (pullback_joint hY) t
  have hd : HasDerivAt b (ofSmooth 0 (encode (scalarRate Y (f r)))) r := by
    apply FlowSobolevGenerator.hasDerivAt_of_ambient
    exact scalar_generator Y hY p 0 r
  have hx : HasDerivAt (fun a => P (a-t) (b r))
      (P (r-t) (ofSmooth 0 (encode (transport Y (f r))))) r := by
    have h := (FlowSobolevGenerator.pullback_ofSmooth_hasDerivAt
      (field Y) (field_div hY) 0 (encode (f r)) (r-t)).scomp r ((hasDerivAt_id' r).sub_const t)
    rw [one_smul,transport_encode hY] at h
    exact h
  have h := moving_derivative (fun a => P (a-t)) hp hx hd
  exact frame_image hY (f := f) (h.congr_deriv (cancel Y (f r) (P (r-t))))

end SingleControl.Theorems.RankTransport
