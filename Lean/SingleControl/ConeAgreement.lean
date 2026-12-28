module
public import SingleControl.ConeFluxRight

/-! # Agreement with the strong vorticity equation -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 240000
open Planar.ArcControl
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {T K ν M : ℝ} {l : VelocityInterpolation Ω K}
  {r : ℝ → Scalar Ω} {R Z P F : ℝ → H Ω} {w : V Ω T}
  {L : ℝ → Scalar Ω →L[ℝ] H Ω} {B : V Ω T →L[ℝ] Load Ω T}
  {f : Lp (H Ω) 2 (time T)} {g : Signals c T}

def recovered (h : Domain Ω Γ) (r : ℝ → Scalar Ω) (t : ℝ) :=
  val Ω (reconstruction h.curl_bijective (r t))

/-- Vorticity solution in flux form. The velocity is the sum of its
zero-normal reconstruction and the prescribed background. The Green
formula imposes the physical arclength data on the two arcs. -/
structure StrongFlux (h : Domain Ω Γ) (ν : ℝ)
    (Z F : ℝ → H Ω) (g : Signals c T) (r : ℝ → Scalar Ω) (R : ℝ → H Ω) : Prop where
  continuous : ContinuousOn r (Icc 0 T)
  dissipation : MemLp R 2 (time T)
  trace : ∀ᵐ t ∂time T, WallGreen c (r t) (R t) (g t)
  transport : ∃ P : ℝ → H Ω,
    (∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict Ω,
      P t x = r t x • (recovered h r t x + Z t x)) ∧
    MemLp (fun t => P t - ν • R t + turnField Ω (F t)) 2 (time T) ∧
    WeakFlux T r (fun t => P t - ν • R t + turnField Ω (F t))


private theorem physical_balance (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    {A Y b D F : H Ω} {q : BoundaryData c} {t : ℝ} {η : ℝ}
    (hs : WallGreen c (curl Ω (w t)) D q)
    (hu : ∀ᵐ x ∂volume.restrict Ω, A x =
      curl Ω (w t) x • (val Ω (w t) x + Y x))
    (hm : ∀ᵐ x ∂volume.restrict Ω, b x = curl Ω (w t) x • Y x)
    (hf : f t = F) (z : X Ω) (he : η = -⟪val Ω z,turnField Ω b⟫_ℝ) :
    -⟪val Ω z,turnField Ω (A-ν • D+turnField Ω F)⟫_ℝ =
      velocityRHS l ν f w t z + ν * ⟪q,traceMap h c (tangent Ω z)⟫_ℝ + η := by
  rw [velocityRHS_apply,hf,he]
  exact WallGreen.total_flux h l ν hs rfl hu hm F z

private theorem strong_rhs (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hg : ∀ᵐ t ∂time T, WallGreen c (r t) (R t) (g t))
    (hA : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict Ω,
      P t x = r t x • (recovered h r t x + Z t x))
    (hf : ⇑f =ᵐ[time T] F) (hl : Multiplies T Z L) (hb : Transported B L)
    (hw : ⇑w =ᵐ[time T] fun t => reconstruction h.curl_bijective (r t)) (z : X Ω) :
    ∀ᵐ s ∂time T, -⟪val Ω z,turnField Ω (P s-ν • R s+turnField Ω (F s))⟫_ℝ =
      rhs l ν w (wallLoad h ν f g+B w) s z := by
  filter_upwards [hg,hA,hl,hb w,hw,hf,wall_rhs h l ν f g B w z]
    with s hs hu hm hv hw' hf' hd
  refine Eq.trans ?_ hd.symm
  refine physical_balance h l (Y := Z s) ?_ ?_ (hm _) hf' z (hv z)
  · rw [hw',curl_reconstruction]
    exact hs
  · rw [hw',curl_reconstruction]
    exact hu

theorem StrongFlux.test (a : StrongFlux h ν Z F g r R) (l : VelocityInterpolation Ω K)
    (hf : ⇑f =ᵐ[time T] F) (hl : Multiplies T Z L) (hb : Transported B L)
    (hw : ⇑w =ᵐ[time T] fun t => reconstruction h.curl_bijective (r t))
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : X Ω) :
    ⟪val Ω z,recovered h r t⟫_ℝ = ⟪val Ω z,recovered h r 0⟫_ℝ +
      ∫ s in (0:ℝ)..t, rhs l ν w (wallLoad h ν f g+B w) s z := by
  refine a.transport.elim ?_
  intro A hA
  refine (flux_velocity h hA.2.1 hA.2.2 ht z).trans (congrArg (⟪val Ω z,recovered h r 0⟫_ℝ + ·)
    (interval_congr ?_ ht))
  exact strong_rhs h l a.trace hA.1 hf hl hb hw z

/-- Every strong solution gives the variational solution for the same
forcing and wall trace. Only the zero-normal part is the unknown. -/
theorem StrongFlux.rough (a : StrongFlux h ν Z F g r R) (l : VelocityInterpolation Ω K)
    (hf : ⇑f =ᵐ[time T] F) (hz : Velocity T M Z) :
    ∃ w : V Ω T, (⇑w =ᵐ[time T] fun t => reconstruction h.curl_bijective (r t)) ∧
      Solution l ν (recovered h r 0) Z f (wallSignal h c T g) w (recovered h r) := by
  have hc : ContinuousOn (fun t => reconstruction h.curl_bijective (r t)) (Icc 0 T) :=
    (reconstruction h.curl_bijective).continuous.comp_continuousOn a.continuous
  have hm : MemLp (fun t => reconstruction h.curl_bijective (r t)) 2 (time T) :=
    hc.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  refine hz.spatial.elim ?_
  intro L hl
  refine (hl.transport hz h.isOpen).elim ?_
  intro B hb
  refine ⟨hm.toLp _,hm.coeFn_toLp,wallSignal_trace h g,L,B,hl,hb,
    (val Ω).continuous.comp_continuousOn hc,rfl,fun t _ => val_mem Ω _,?_,?_⟩
  · exact hm.coeFn_toLp.symm.mono fun _ he => congrArg (val Ω) he
  exact fun _ ht z => a.test l hf hl hb hm.coeFn_toLp ht z

theorem StrongFlux.agreement (a : StrongFlux h ν Z F g r R)
    (hf : ⇑f =ᵐ[time T] F) (hz : Velocity T M Z) (hM : 0 ≤ M) (hν : 0 < ν)
    {U : ℝ → H Ω}
    (b : Solution l ν (recovered h r 0) Z f (wallSignal h c T g) w U) :
    EqOn U (recovered h r) (Icc 0 T) ∧
      ⇑w =ᵐ[time T] fun t => reconstruction h.curl_bijective (r t) := by
  refine (a.rough l hf hz).elim ?_
  intro v hv
  have eq := b.unique hv.2 h hν hz hM
  exact ⟨eq.1,eq.2.symm ▸ hv.1⟩
end SingleControl.Cone.Rough
