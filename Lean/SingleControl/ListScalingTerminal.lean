module
public import SingleControl.ListScalingRHS
public import SingleControl.ConeScalarInput

/-! # Time and viscosity change for the physical wall endpoint -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Scaling
open LocalizedBoundary LocalizedBoundary.Spatial Set MeasureTheory Filter
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {dom : Domain Ω Γ} {p : Densities c}
  {φ α : ℝ → ℝ} {Y : H Ω} {T ν K : ℝ} {l : VelocityInterpolation Ω K}


theorem rescale_integral (ν t : ℝ) (f : ℝ → ℝ) :
    (∫ r in (0:ℝ)..t, ν^2 * f (ν*r)) = ν * (∫ s in (0:ℝ)..(ν*t), f s) := by
  rw [intervalIntegral.integral_const_mul,sq,mul_assoc,
    intervalIntegral.mul_integral_comp_mul_left,mul_zero]

private theorem change_path {x : H Ω} {w : V Ω T} {w' : V Ω (ν*T)} {U : ℝ → H Ω}
    {b : Load Ω T} {b' : Load Ω (ν*T)} (hν : 0 < ν)
    (hw : ⇑w =ᵐ[time T] fun t => ν • w' (ν*t))
    (h : ∀ z : X Ω, ∀ᵐ t ∂time T, rhs l ν w b t z = ν^2 * rhs l 1 w' b' (ν*t) z)
    (hp : Cone.Rough.Path l 1 (ν⁻¹ • x) w' b' U) :
    Cone.Rough.Path l ν x w b (fun t => ν • U (ν*t)) := by
  have hs : MapsTo (fun t => ν*t) (Icc 0 T) (Icc 0 (ν*T)) :=
    fun _ ht => ⟨mul_nonneg hν.le ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩
  refine ⟨(hp.continuous.comp (continuous_const.mul continuous_id).continuousOn hs).const_smul ν,
    ?_,fun t ht => (Solenoidal Ω).smul_mem ν (hp.tangent _ (hs ht)),?_,?_⟩
  · simp only [mul_zero,hp.initial,smul_inv_smul₀ hν.ne']
  · filter_upwards [hw,(clock hν).ae hp.agrees] with t ht ht'
    rw [ht',ht,map_smul]
  · intro t ht z
    have he := hp.equation _ (hs ht) z
    have hv := interval_congr (h z) ht
    change ⟪val Ω z,ν • U (ν*t)⟫_ℝ = _
    rw [real_inner_smul_right,he,hv,rescale_integral ν t (fun s => rhs l 1 w' b' s z),mul_add,real_inner_smul_right,
      mul_inv_cancel_left₀ hν.ne']

theorem path {x : H Ω} {f : Reset.Drive Ω T} {f' : Reset.Drive Ω (ν*T)}
    {g : Lp (H1 Ω) 2 (time T)} {g' : Lp (H1 Ω) 2 (time (ν*T))}
    {w : V Ω T} {w' : V Ω (ν*T)} {U : ℝ → H Ω}
    {B : V Ω T →L[ℝ] Load Ω T} {B' : V Ω (ν*T) →L[ℝ] Load Ω (ν*T)}
    {L L' : ℝ → Scalar Ω →L[ℝ] H Ω} (hν : 0 < ν)
    (hf : ⇑f =ᵐ[time T] fun t => ν^2 • f' (ν*t))
    (hg : ⇑g =ᵐ[time T] fun t => ν • g' (ν*t))
    (hw : ⇑w =ᵐ[time T] fun t => ν • w' (ν*t))
    (hl : Multiplies T (fun t => amplitude ν α t • Y) L) (hb : Transported B L)
    (hl' : Multiplies (ν*T) (fun t => α t • Y) L') (hb' : Transported B' L')
    (hp : WallPath l 1 (ν⁻¹ • x) B' f' g' w' U) :
    WallPath l ν x B f g w (fun t => ν • U (ν*t)) := by
  exact change_path hν hw (scaled_rhs l hν hf hg hw hl hb hl' hb') hp

theorem terminal (hY : ProfileLift p Y) (hα : Continuous α) (hν : 0 < ν)
    {x : Solenoidal Ω} {f : Reset.Drive Ω T} {f' : Reset.Drive Ω (ν*T)}
    {g : Signals c T} {g' : Signals c (ν*T)} {y : X Ω}
    (hf : ⇑f =ᵐ[time T] fun t => ν^2 • f' (ν*t))
    (hg : ⇑(wallSignal dom c T g) =ᵐ[time T] fun t => ν • wallSignal dom c (ν*T) g' (ν*t))
    (h : Terminal dom Y 1 (ν*T) (ν⁻¹ • x) f' α g' y) :
    Terminal dom Y ν T x f (amplitude ν α) g (ν • y) := by
  have ha : Continuous (amplitude ν α) :=
    continuous_const.mul (hα.comp (continuous_const.mul continuous_id))
  obtain ⟨M,hM,hv⟩ := hY.velocity dom ha T
  refine (hv.transport hM dom.isOpen).elim ?_
  intro L hL
  refine hL.elim ?_
  intro B hB
  obtain ⟨K,l,w',U,hu,he⟩ := h
  refine (stretch (E := X Ω) (T := T) hν w').elim ?_
  intro w hw
  refine ⟨K,l,w,fun t => ν • U (ν*t),⟨wallSignal_trace dom g,L,B,hB.1,hB.2.1,?_⟩,?_⟩
  · refine hu.2.elim ?_
    intro L' hL'
    refine hL'.elim ?_
    intro B' hB'
    exact path hν hf hg hw hB.1 hB.2.1 hB'.1 hB'.2.1 hB'.2.2
  · exact (congrArg (ν • ·) he).trans (map_smul (val Ω) ν y).symm

end SingleControl.Reflection.Scaling
