module
public import SingleControl.JointWallNegative
public import SingleControl.Theorems.CycleInputs

/-! # A silent physical trace cannot create tangential velocity from rest

Test the individual availability condition on a singleton of zero initial data
and body forces. At every horizon the effective terminal velocity must vanish
for every compactly supported smooth time coefficient, of either sign.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.ZeroTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ α : ℝ → ℝ} {T M : ℝ}
    {l : VelocityInterpolation Ω M} {g : Signals c T}
    {w : V Ω T} {U : ℝ → H Ω}


theorem silent_path (l : VelocityInterpolation Ω M)
    (B : V Ω T →L[ℝ] Load Ω T) :
    Cone.Rough.WallPath l 1 0 B 0 0 0 (fun _ => 0) := by
  unfold Cone.Rough.WallPath
  have h : Cone.Rough.source (wallMap Ω T 1) 0 0 = 0 :=
    (congrArg₂ (· + ·) (body Ω T).map_zero (wallMap Ω T 1).map_zero).trans (zero_add _)
  have he := (congrArg₂ (· + ·) h B.map_zero).trans (zero_add _)
  exact Eq.mpr (congrArg (fun F => Path l 1 0 0 F 0) he) (path_zero l 1 T)

theorem silent_reads (dom : Domain Ω Γ) (hY : ProfileLift p Y) (hα : Continuous α) :
    Reads dom Y 0 0 α (0 : Signals c T) 0 := by
  obtain ⟨_,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨R,hR,hz⟩ := hY.velocity dom hα T
  obtain ⟨L,B,hL,hB,_⟩ := hz.transport hR dom.isOpen
  refine ⟨_,l,0,fun _ => 0,⟨wallSignal_trace dom 0,L,B,hL,hB,?_⟩,?_⟩
  · rw [map_zero]
    exact silent_path l B
  change 0 = val Ω (reconstruction dom.curl_bijective 0)
  rw [map_zero,map_zero]

theorem silent_signal (c : Arcs Ω Γ) (α : ℝ → ℝ) (T : ℝ) :
    JointTrace c 0 α (0 : Signals c T) := by
  filter_upwards [Lp.coeFn_zero (BoundaryData c) 2 (time T)] with t ht
  rw [ht,Pi.zero_apply]
  filter_upwards [Lp.coeFn_zero ℝ 2 (Cone.Inlet.ds c)] with y hy
  rw [hy,Pi.zero_apply,mul_zero]

theorem silent_effective (hY : ProfileLift p Y) (ha : Available dom c Y 0 φ)
    (hT : 0 < T) (hα : Control T T α) (hg : JointTrace c φ α g)
    {z : Scalar Ω} (hz : Reads dom Y 0 0 0 g z) : z = 0 := by
  by_contra hn
  let G := ContinuousMap.const Unit g
  have hi (i : Unit) : ∀ᵐ t ∂time T,
      ⇑(G i t) =ᵐ[Cone.Inlet.ds c] fun r =>
        (0 : ℝ → ℝ) t * (0 : ℝ → ℝ) r + α t * φ r := by
    simpa [G,JointTrace] using hg
  obtain ⟨B,⟨J,hB⟩,_,_,hb⟩ := ha T 1 ‖z‖ hT one_pos (norm_pos_iff.mpr hn)
    Unit Unit 0 0 (fun _ => 0) (fun _ => α) ∅ _ (silent_background Unit T)
    (one_background hα) G hi
  have h := hb () () 0 (silent_signal c (B ()) T) 0 z
    (silent_reads dom hY (hB.valid ()).smooth.continuous) hz
  rw [zero_sub,norm_neg] at h
  exact lt_irrefl _ h

theorem smooth_endpoint (hY : ProfileLift p Y) (ha : Available dom c Y 0 φ)
    (hT : 0 < T) (hα : Control T T α) (hg : JointTrace c φ α g)
    (hu : Solution l 1 0 (fun _ => (0 : ℝ) • Y) 0 (wallSignal dom c T g) w U) :
    U T = 0 := by
  obtain ⟨b,hb,hfree⟩ := background_free hT (one_background hα)
  have hu' : Idle b 0 g := by
    have hi := idle_trace hb.1 hg (hfree ())
    exact hi.mono fun _ ht => ⟨rfl,ht.2⟩
  obtain ⟨Z,hZ⟩ := response (A := fun _ : Unit => 0) dom hY continuous_const
    0 0 (ContinuousMap.const Unit g) hb.1 hb.2 (fun _ => hu')
  have hz : Reads dom Y 0 0 0 g (Z ()) := hZ ()
  have he := hz.determines hY continuous_const hT.le hu
  rw [silent_effective hY ha hT hα hg hz] at he
  exact he.trans (show val Ω (reconstruction dom.curl_bijective 0) = 0 by rw [map_zero,map_zero])

end SingleControl.Theorems.ZeroTrace
