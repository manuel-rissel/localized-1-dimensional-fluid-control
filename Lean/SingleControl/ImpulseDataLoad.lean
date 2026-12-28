module
public import SingleControl.ImpulseDataDrift
public import SingleControl.ConeModal

/-! # The body force and wall trace induce the background load -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.AppendixWall (Correction correction correction_ae)

variable {A E Γ Ω : Set Plane} {J T δ : ℝ} {f : Frame J} {b : ℝ}
  {g : Lp (H (interior A)) 2 (time T)}
  {g' : ℕ → Lp (H (interior A)) 2 (time T)}

def load (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (g : Lp (H (interior A)) 2 (time T)) (D : Correction J T) :=
  Cone.Rough.body (interior A) T g + correction tube dom T D

theorem load_limit (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    {D : Correction J T} {D' : ℕ → Correction J T}
    (hg : Tendsto g' atTop (𝓝 g)) (hD : Tendsto D' atTop (𝓝 D)) :
    Tendsto (fun n => load tube dom (g' n) (D' n)) atTop (𝓝 (load tube dom g D)) :=
  (((Cone.Rough.body (interior A) T).continuous.tendsto _).comp hg).add
    (((correction tube dom T).continuous.tendsto _).comp hD)


theorem free_add {b : ℝ} {g : Lp (H Ω) 2 (time T)}
    {D : Load Ω T} (hb : 0 ≤ b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc b T), D t = 0) :
    BodyOnly b (Cone.Rough.body Ω T g + D) g := by
  have hm : volume.restrict (Icc b T) ≤ time T :=
    Measure.restrict_mono_set _ (Icc_subset_Icc_left hb)
  filter_upwards [ae_mono hm (body_eq g),hd,ae_mono hm
    (Lp.coeFn_add (Cone.Rough.body Ω T g) D)] with t ht hy ha
  rw [ha,Pi.add_apply,ht,hy,add_zero]

theorem load_free (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    {D : Correction J T} (hb : 0 ≤ b) (hD : ∀ᵐ t ∂volume.restrict (Icc b T), D t = 0) :
    BodyOnly b (load tube dom g D) g := by
  refine free_add hb ?_
  have hm : volume.restrict (Icc b T) ≤ time T :=
    Measure.restrict_mono_set _ (Icc_subset_Icc_left hb)
  filter_upwards [ae_mono hm (correction_ae tube dom D),hD] with t ht hz
  apply ContinuousLinearMap.ext
  intro w
  rw [ht,hz,map_zero,zero_apply,zero_apply]

end SingleControl.ImpulseData
