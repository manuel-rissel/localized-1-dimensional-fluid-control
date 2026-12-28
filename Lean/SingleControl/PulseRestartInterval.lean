module
public import SingleControl.PulseRestartData

/-! # A scalar solution gives an interval of the velocity balance -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall SingleControl.Mesh
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {v : H1 Ω} {s : Switched.Stream}
  {a b T K C : ℝ} {l : VelocityInterpolation Ω K} {D : Load Ω T}
  {F : ℝ → H Ω} {α : ℝ → ℝ} {g : ℝ → Plane → ℝ}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {x y : Scalar Ω} {n : ℕ}


def jet (dom : Domain Ω Γ) (w : ℝ → Scalar Ω) (t : ℝ) :=
  reconstruction dom.curl_bijective (w t)

def value (dom : Domain Ω Γ) (w : ℝ → Scalar Ω) (t : ℝ) := recover dom (w t)

def tangent (dom : Domain Ω Γ) (x : Scalar Ω) : Solenoidal Ω :=
  ⟨recover dom x, val_mem Ω (reconstruction dom.curl_bijective x)⟩

theorem load_mem {J : ℝ → H Ω} {A : ℝ → X Ω →L[ℝ] ℝ}
    (hJ : MemLp J 2 (time (b-a)))
    (he : (fun t => A (a+t)) =ᵐ[time (b-a)] fun t =>
      -testPair (val Ω) (turnField Ω (J t))) :
    MemLp A 2 (volume.restrict (Icc a b)) := by
  have hm : MemLp (fun t => -testPair (val Ω) (turnField Ω (J t))) 2 (time (b-a)) :=
    ((hJ.continuousLinearMap_comp (turnField Ω)).continuousLinearMap_comp (testPair (val Ω))).neg
  exact unshift_mem hm he.symm

theorem Data.interval (d : Data dom s v T F α g D M)
    (ha : 0 ≤ a) (hb : b ≤ T) {z : ℝ → Scalar Ω}
    {R : ℝ → H Ω} {u : ℝ → H1 Ω} (h : Sol dom s a b F α g x z R u)
    (l : VelocityInterpolation Ω K) :
    IntervalLaw l D M a b (jet dom (fun t => z (t-a))) (value dom (fun t => z (t-a)))
      (recover dom x) (recover dom (z (b-a))) := by
  have h' := h
  unfold Sol at h'
  obtain ⟨P,hP,hf,hw⟩ := h'.transport
  simp only [one_smul] at hf hw
  have he := d.rate_ae ha hb h l hP
  have hi : MapsTo (fun t => t-a) (Icc a b) (Icc 0 (b-a)) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have hc := h'.continuous.comp (continuous_id.sub continuous_const).continuousOn hi
  have hu := (reconstruction dom.curl_bijective).continuous.comp_continuousOn hc
  refine ⟨hu.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _), ?_,
    by rw [value,sub_self,h'.initial],rfl,(recover dom).continuous.comp_continuousOn hc,
    fun t _ => (tangent dom (z (t-a))).property,EventuallyEq.rfl,?_⟩
  · exact load_mem hf he
  intro t ht w
  let A := fun r => rate l D M (jet dom (fun t => z (t-a))) r w
  have hz := flux_velocity dom hf hw (hi ht) w
  rw [h'.initial] at hz
  refine hz.trans (congrArg (_ + ·) ?_)
  have hh : (fun t => -⟪val Ω w,turnField Ω
      (P t - R t + turnField Ω (F (a+t)))⟫_ℝ) =ᵐ[time (b-a)] fun t => A (a+t) :=
    he.symm.mono fun t he => congrArg (fun f => f w) he
  refine (interval_congr hh (hi ht)).trans ?_
  rw [intervalIntegral.integral_comp_add_left A a, add_zero, add_sub_cancel]

end SingleControl.PulseRestart
