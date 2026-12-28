module
public import SingleControl.EndpointRankAnalytic
public import Boundary.StrongEvolution

/-! # Reading Navier–Stokes curl paths in the analytic residual -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {ν T : ℝ} {u : X Ω} {f : ℝ → H Ω}
  {e : EnergyVelocity Ω ν T (val Ω u) f} {dom : Domain Ω Γ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

def path (q : CurlPath e) : State Ω T :=
  (⟨fun t => q.z t,continuousOn_iff_continuous_domRestrict.mp q.continuous⟩,
    q.dissipation.toLp q.G)

theorem path_ae (q : CurlPath e) : ⇑(path q).2 =ᵐ[τ] q.G := q.dissipation.coeFn_toLp

theorem path_at (q : CurlPath e) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    (path q).1 ⟨t,ht⟩ = q.z t := rfl

theorem Products.advect (p : Products dom) {G : H Ω} (h : DirichletGraph (curl Ω u) G) :
    p.M G (curl Ω u) = LocalizedBoundary.advect u (curl Ω u) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  apply Lp.ext
  filter_upwards [p.right h (curl Ω u),advect_ae l u h] with y hm ha
  rw [hm,ha,reconstruction_curl]

theorem transport_ae (p : Products dom) (hT : 0 < T) (q : CurlPath e) :
    ⇑(act hT (lift T p.M (path q).2) (path q).1) =ᵐ[τ]
      fun t => advect (e.w t) (curl Ω (e.w t)) := by
  filter_upwards [lift_act_ae hT p.M (path q).2 (path q).1,ae_restrict_mem measurableSet_Icc,
    q.gradient,q.agrees,path_ae q] with t hm ht hg hz hG
  rw [hz] at hg
  rw [hm ht,path_at,hG,hz]
  exact p.advect hg

theorem drift_ae (hT : 0 < T) (D : Drift Ω T) (q : CurlPath e) :
    ⇑(act hT D (path q).1) =ᵐ[τ] fun t => D t (q.z t) := by
  filter_upwards [act_ae hT D (path q).1,ae_restrict_mem measurableSet_Icc] with t hm ht
  rw [hm ht,path_at]

theorem path_heat (hT : 0 < T) (q : CurlPath e) {J : Flux Ω T}
    (hJ : ⇑J =ᵐ[τ] fun t => advect (e.w t) (curl Ω (e.w t)) + turnField Ω (f t)) :
    Heat ν (curl Ω u) J (path q) := by
  refine ⟨⟨q.z,q.G,(q.value 0 (left_mem_Icc.mpr hT.le) u e.initial.symm).symm,
    q.continuous,q.gradient,q.dissipation,q.equation.congr_flux ?_⟩,rfl⟩
  filter_upwards [hJ] with t he
  rw [he,curlFlux]
  abel

private theorem flux_mix {b j z : ℝ → H Ω} {d m G : Flux Ω T}
    (hb : ⇑d =ᵐ[τ] b) (hj : ⇑m =ᵐ[τ] j)
    (he : ∀ᵐ t ∂τ, z t = b t + G t) :
    ⇑(d + m + G) =ᵐ[τ] fun t => j t + z t := by
  filter_upwards [Lp.coeFn_add (d + m) G,Lp.coeFn_add d m,hb,hj,he] with t ha hh h₁ h₂ h₃
  rw [ha,Pi.add_apply,hh,Pi.add_apply,h₁,h₂,h₃]
  abel

private theorem act_balance (hT : 0 < T) (D M : Drift Ω T) (w : Curl Ω T)
    (G : Flux Ω T) :
    act hT D w + act hT M w + G - act hT (D+M) w = G := by
  have hh : act hT (D+M) w = act hT D w + act hT M w := map_add ((act hT).flip w) D M
  exact (congrArg (fun v => act hT D w + act hT M w + G - v) hh).trans
    (add_sub_cancel_left _ _)

theorem curl_evolves (p : Products dom) (hT : 0 < T) (q : CurlPath e)
    {D : Drift Ω T} {G : Flux Ω T}
    (he : ∀ᵐ t ∂τ, turnField Ω (f t) = D t (q.z t) + G t) :
    Evolves p hT ν (curl Ω u) D G (path q) := by
  have hf := flux_mix (z := fun t => turnField Ω (f t))
    (drift_ae hT D q) (transport_ae p hT q) he
  exact ⟨_,path_heat hT q hf,act_balance hT D (lift T p.M (path q).2) (path q).1 G⟩

def rotate (Ω : Set Plane) (T : ℝ) : Flux Ω T →L[ℝ] Flux Ω T :=
  (turnField Ω).compLpL 2 (volume.restrict (Icc (0:ℝ) T))

theorem rotate_ae (F : Flux Ω T) :
    ⇑(rotate Ω T F) =ᵐ[τ] fun t => turnField Ω (F t) :=
  (turnField Ω).coeFn_compLpL F

theorem forced_evolves (p : Products dom) (hT : 0 < T) (q : CurlPath e)
    {F : Flux Ω T} (he : ⇑F =ᵐ[τ] f) :
    Evolves p hT ν (curl Ω u) 0 (rotate Ω T F) (path q) := by
  apply curl_evolves p hT q
  filter_upwards [he,rotate_ae F,Lp.coeFn_zero (Scalar Ω →L[ℝ] H Ω) 2 τ] with t ht hr hz
  rw [hr,ht,hz,Pi.zero_apply,zero_apply,zero_add]

end SingleControl.EndpointRank
