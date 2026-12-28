module
public import SingleControl.PassiveTracePhysicalPartition
public import SingleControl.AppendixWallTime
public import SingleControl.AppendixWallCorrection

/-! # Sampling the ambient signal on the full boundary over time -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough
open scoped ContDiff Topology InnerProductSpace

variable {A E Γ : Set Plane} {L δ θ T : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ}
  {φ ψ : Plane → ℝ} {u g : Flow}


open SingleControl.AppendixWall (Correction time_sample)

/-- A continuous family of ambient signals gives a continuous family of
square-integrable time-dependent boundary data in arclength coordinates. -/
theorem sample_family {S : Type} [TopologicalSpace S] (f : Frame L) (T : ℝ)
    {u : S → Flow} (hu : Continuous (fun z : (S × ℝ) × Plane => u z.1.1 z.1.2 z.2)) :
    ∃ F : S → Correction L T, Continuous F ∧
      ∀ k, ∀ᵐ t ∂time T, ⇑(F k t) =ᵐ[volume.restrict (Ico (0:ℝ) L)] u k t ∘ f.point := by
  unfold Correction Calibration.Wall
  rw [restrict_Ico_eq_restrict_Icc]
  obtain ⟨v,hv,he⟩ := time_sample (g := fun z : S × ℝ => u z.1 z.2 ∘ f.point) L
    (hu.comp (continuous_fst.prodMk (f.cp.comp continuous_snd)))
  obtain ⟨F,hF,hq⟩ := time_sample (g := fun k t => v (k,t)) T hv
  refine ⟨F,hF,fun k => ?_⟩
  filter_upwards [hq k] with t ht
  rw [ht]
  exact he (k,t)

/-- The smooth physical trace always has an arclength representative. -/
theorem sample_signal (f : Frame L) (T : ℝ)
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ∃ signal : Correction L T,
      ∀ᵐ t ∂time T, ⇑(signal t) =ᵐ[volume.restrict (Ico (0:ℝ) L)] g t ∘ f.point := by
  obtain ⟨F,_,hF⟩ := sample_family f T (u := fun _ : Unit => g)
    (hg.continuous.comp (continuous_fst.snd.prodMk continuous_snd))
  exact ⟨F (),hF ()⟩

end SingleControl.PassiveTrace
