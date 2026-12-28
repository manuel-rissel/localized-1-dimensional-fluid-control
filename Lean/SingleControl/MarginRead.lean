module
public import SingleControl.MarginOrigins
public import SingleControl.ConeActive

/-! # Reading the endpoint of the lifted positive scalar equation -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable {D : Chart Ω (frontier Ω)} {f : C(K,Drive Ω d)}

variable [pa : GatePair] {m : HarmonicLifts D} {j : TraceLifts m}
    {U : ℝ → H Ω} {x : Scalar Ω} {f' : Drive Ω d} {g : Signals c d} {z : Scalar Ω}

theorem push_reads (dom : Domain Ω Γ)
    (hD : c.Aligned D) (hφ : SingleControl.Inlet.Trace c φ)
    (hp : GatePair.trace = Planar.InletProof.pull c ((3/2:ℝ) • φ))
    (hd : 0 < d) (hc : Control d d α)
    (hf : MemLp U 2 (volume.restrict (Icc a (a+d))))
    (hf' : ⇑f' =ᵐ[time d] fun t => U (a+t)) (hg : JointTrace c φ α g)
    (s : ScalarSegment j 1 a (a+d) U (reconstruction m.mean.dom.curl_bijective x)
      0 (Wall.scale (JointWall.delay a α))) (hs : s.graphBound) (he : z = s.z (a+d)) :
    Reads dom (oneLift j) (Reset.recover dom x) f' α g z := by
  let A := JointWall.delay a α
  have hA : Continuous A := hc.smooth.continuous.comp (continuous_id.sub continuous_const)
  have hsupp := support_interval hc a
  have hβ : Continuous (Wall.scale A) := continuous_const.mul hA
  have h₀ : Wall.scale A a = 0 := by rw [Wall.scale,zero_before hA hsupp a le_rfl,mul_zero]
  have h₁ : Wall.scale A (a+d) = 0 := by rw [Wall.scale,end_zero hA hsupp,mul_zero]
  have heq (t) : A (a+t) = α t := by simp only [A,JointWall.delay,add_sub_cancel_left]
  have hg' : ∀ᵐ t ∂time d, ⇑(g t) =ᵐ[Cone.Inlet.ds c] fun y => A (a+t) * φ y := by
    simp_rw [heq]
    exact hg
  obtain ⟨C,_,hz⟩ := scaled_bounded j hA a d
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨v,hv⟩ := segment_solution s hs dom hd continuous_const hβ hf
    (hg'.mono fun t ht => lift_green j hD hφ hp A _ ht) hz h₀ l hf'
  have hb : (fun t => liftBackground j 0 (Wall.scale A) (a+t)) =
      (fun t => α t • oneLift j) := by
    funext t
    exact (scaled_velocity j A (a+t)).trans (by rw [heq])
  rw [hb] at hv
  refine ⟨M,l,v,_,hv,?_⟩
  change recovered dom (totalCurl s) (a+d) = _
  rw [recovered,totalCurl,h₁,zero_smul,add_zero,he]
  rfl

end SingleControl.Reversal
