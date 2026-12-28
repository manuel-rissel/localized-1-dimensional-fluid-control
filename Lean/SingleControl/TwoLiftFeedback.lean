module
public import SingleControl.TwoLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # An affine perturbation of the homogeneous vorticity flux -/
@[expose] public noncomputable section
namespace SingleControl.TwoLift
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {h : Domain Ω Γ}
  {T : ℝ} {Y : H Ω} {x : Scalar Ω} {F G P J D : ℝ → H Ω}
  {α a b : ℝ → ℝ} {W Z : ℝ → Scalar Ω} {z₀ z₁ : Scalar Ω} {D₀ D₁ : H Ω}
  {ζ₀ ζ₁ : Plane → ℝ} {g : Signals c T}
local notation "μ" => volume.restrict Ω


theorem turn_twice (u : H Ω) : turnField Ω (turnField Ω u) = -u := by
  apply Lp.ext
  filter_upwards [turnField_ae (turnField Ω u),turnField_ae u,Lp.coeFn_neg u] with x hv hu hn
  rw [hv,hu,hn,Pi.neg_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

/-- An arbitrary continuous affine flux is absorbed by a quarter-turned
volumetric feedback, then read back from the homogeneous curl equation. -/
theorem homogeneous (h : Domain Ω Γ) (hT : 0 < T) (x : Scalar Ω)
    (hf : MemLp F 2 (time T)) (hJ : Continuous J)
    {M : ℝ → Scalar Ω →L[ℝ] H Ω} (hM : Continuous M) :
    ∃ (U : ℝ → Scalar Ω) (R Q : ℝ → H Ω), U 0 = x ∧ ContinuousOn U (Icc 0 T) ∧
      MemLp R 2 (time T) ∧ (∀ᵐ t ∂time T, DirichletGraph (U t) (R t)) ∧
      (∀ᵐ t ∂time T, ∀ᵐ y ∂μ, Q t y = U t y • recover h (U t) y) ∧
      MemLp (fun t => Q t - R t + turnField Ω (F t) + (J t + M t (U t))) 2 (time T) ∧
      WeakFlux T U (fun t => Q t - R t + turnField Ω (F t) + (J t + M t (U t))) := by
  let d : Feedback Ω Unit := {
    b := fun _ t => -(turnField Ω (J t))
    L := fun _ t => -((turnField Ω).comp (M t))
    cb := ((turnField Ω).continuous.comp (hJ.comp continuous_snd)).neg
    cL := (continuous_const.clm_comp (hM.comp continuous_snd)).neg }
  let v := reconstruction h.curl_bijective x
  obtain ⟨u,_,hu⟩ := d.solve h zero_lt_one hT v F hf
  obtain ⟨e,q,hq⟩ := hu ()
  have hi : q.z 0 = x := by
    rw [← q.value _ (left_mem_Icc.mpr hT.le) v e.initial.symm]
    exact curl_reconstruction _ _
  let Q := fun t => advect (e.w t) (curl Ω (e.w t))
  have hc : (fun t => curlFlux 1 (e.w t) (q.G t) (d.input hT F () (u ()) t)) =ᵐ[time T]
      fun t => Q t - q.G t + turnField Ω (F t) + (J t + M t (q.z t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [curlFlux,Feedback.input,Feedback.correction,projIcc_of_mem _ ht,← hq ⟨t,ht⟩,Q,d,
      one_smul,map_add,map_neg,neg_apply,ContinuousLinearMap.comp_apply,
      turn_twice,neg_neg]
    abel
  refine ⟨q.z,q.G,Q,hi,q.continuous,q.dissipation,q.gradient,?_,
    q.flux.ae_eq hc,q.equation.congr_flux hc⟩
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  filter_upwards [q.gradient,q.agrees] with t hg ha
  have hm := hg.memLp
  rw [ha] at hm ⊢
  rw [show recover h (curl Ω (e.w t)) = val Ω (e.w t) from by
    simp only [recover,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      reconstruction_curl]]
  exact Injection.product_ae l (e.w t) hm

end SingleControl.TwoLift
