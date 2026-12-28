module
public import SingleControl.ConePhysicalControl

/-! # Restarting an arbitrary loaded trajectory -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 480000
variable {Ω Γ : Set Plane} {h : Domain Ω Γ} {T K ν s D M : ℝ}
  {l : VelocityInterpolation Ω K} {x : H Ω}
  {U Z Y : ℝ → H Ω} {w : V Ω T} {v : V Ω D} {F : Load Ω T} {G : Load Ω D}
  {L : ℝ → Scalar Ω →L[ℝ] H Ω}
  {B : V Ω T →L[ℝ] Load Ω T} {C : V Ω D →L[ℝ] Load Ω D}
  {f : Lp (H Ω) 2 (time T)} {f' : Lp (H Ω) 2 (time D)}
  {g : Lp (H1 Ω) 2 (time T)} {g' : Lp (H1 Ω) 2 (time D)}

theorem shift_preserves (s D : ℝ) :
    MeasurePreserving (fun t => s+t) (time D) (volume.restrict (Icc s (s+D))) := by
  simpa only [add_sub_cancel_left] using EnergyVelocity.restart_measure s (s+D)

theorem shift_ae (hs : 0 ≤ s) (he : s+D ≤ T) {P : ℝ → Prop} (hp : ∀ᵐ t ∂time T, P t) :
    ∀ᵐ t ∂time D, P (s+t) :=
  (shift_preserves s D).quasiMeasurePreserving.ae
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs he) hp)

theorem shift_Lp (hs : 0 ≤ s) (he : s+D ≤ T)
    {E : Type} [NormedAddCommGroup E] (f : Lp E 2 (time T)) :
    ∃ g : Lp E 2 (time D), ⇑g =ᵐ[time D] fun t => f (s+t) := by
  have hm := ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _
    (Icc_subset_Icc hs he))).comp_measurePreserving (shift_preserves s D)
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

private theorem integrable_dual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] ℝ} (ha : MemLp A 2 (time T)) (z : E) :
    IntegrableOn (fun r => A r z) (Icc 0 T) :=
  (ha.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ z)).integrable (by norm_num)

theorem Path.shift (a : Path l ν x w F U) (hs : 0 ≤ s) (he : s+D ≤ T)
    (hv : ⇑v =ᵐ[time D] fun t => w (s+t)) (hg : ⇑G =ᵐ[time D] fun t => F (s+t)) :
    Path l ν (U s) v G (fun t => U (s+t)) := by
  have hm : MapsTo (fun t => s+t) (Icc 0 D) (Icc 0 T) :=
    fun _ ht => ⟨add_nonneg hs ht.1,(add_le_add_right ht.2 s).trans he⟩
  refine ⟨a.continuous.comp (continuous_const.add continuous_id).continuousOn hm,by rw [add_zero],
    fun _ ht => a.tangent _ (hm ht),?_,?_⟩
  · filter_upwards [shift_ae hs he a.agrees,hv] with t ht hv'
    exact ht.trans (congrArg (val Ω) hv'.symm)
  intro t ht z
  let p := fun r => rhs l ν w F r z
  have hi : IntegrableOn p (Icc 0 T) := integrable_dual a.dual z
  have hst : s ≤ s+t := le_add_of_nonneg_right ht.1
  have hsT := hst.trans (hm ht).2
  have hi₀ : IntervalIntegrable p volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
      (hi.mono_set (Icc_subset_Icc_right hsT))
  have hi₁ : IntervalIntegrable p volume s (s+t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
      (hi.mono_set (Icc_subset_Icc hs (hm ht).2))
  have hi₂ : ⟪val Ω z,U (s+t)⟫_ℝ = ⟪val Ω z,U s⟫_ℝ +
      ∫ r in (0:ℝ)..t, p (s+r) := by
    rw [a.equation _ (hm ht),a.equation _ ⟨hs,hsT⟩,
      intervalIntegral.integral_comp_add_left,add_zero,add_assoc]
    exact congrArg (⟪val Ω z,x⟫_ℝ + ·)
      (intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁).symm
  refine hi₂.trans (congrArg (⟪val Ω z,U s⟫_ℝ + ·) (interval_congr ?_ ht))
  filter_upwards [hv,hg] with r hr hs'
  simp only [p,rhs,Pi.add_apply,add_apply,velocityRHS_apply,hr,hs',Pi.zero_apply]

theorem shift_add (hs : 0 ≤ s) (he : s+D ≤ T)
    {E : Type} [NormedAddCommGroup E]
    {x y : Lp E 2 (time T)} {x' y' : Lp E 2 (time D)}
    (hx : ⇑x' =ᵐ[time D] fun t => x (s+t)) (hy : ⇑y' =ᵐ[time D] fun t => y (s+t)) :
    ⇑(x'+y') =ᵐ[time D] fun t => (x+y : Lp E 2 (time T)) (s+t) := by
  filter_upwards [shift_ae hs he (Lp.coeFn_add x y),Lp.coeFn_add x' y',hx,hy] with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.add_apply,Pi.add_apply,h₃,h₄]

theorem shift_source (hs : 0 ≤ s) (he : s+D ≤ T)
    (hf : ⇑f' =ᵐ[time D] fun t => f (s+t)) (hg : ⇑g' =ᵐ[time D] fun t => g (s+t)) (ν : ℝ) :
    ⇑(source (wallMap Ω D ν) f' g') =ᵐ[time D] fun t =>
      source (wallMap Ω T ν) f g (s+t) := by
  refine shift_add hs he (x := body Ω T f) (y := wallMap Ω T ν g)
    (x' := body Ω D f') (y' := wallMap Ω D ν g') ?_ ?_
  · filter_upwards [body_eq f',shift_ae hs he (body_eq f),hf] with t h₁ h₂ h₃
    exact h₁.trans ((congrArg (testPair (val Ω)) h₃).trans h₂.symm)
  filter_upwards [wallMap_ae ν g',shift_ae hs he (wallMap_ae ν g),hg] with t h₁ h₂ h₃
  refine ContinuousLinearMap.ext fun z => ?_
  exact (h₁ z).trans ((congrArg (fun a => ν * ⟪tangent Ω z,a⟫_ℝ) h₃).trans (h₂ z).symm)

theorem shift_transport (hs : 0 ≤ s) (he : s+D ≤ T) (hb : Transported B L)
    (hc : Transported C (fun t => L (s+t)))
    (hv : ⇑v =ᵐ[time D] fun t => w (s+t)) :
    ⇑(C v) =ᵐ[time D] fun t => B w (s+t) := by
  filter_upwards [shift_ae hs he (hb w),hc v,hv] with t h₁ h₂ h₃
  refine ContinuousLinearMap.ext fun z => ?_
  exact (h₂ z).trans ((congrArg (fun a => -⟪val Ω z,turnField Ω (L (s+t) (curl Ω a))⟫_ℝ)
    h₃).trans (h₁ z).symm)

/-- Translate the rough equation to any later subinterval. The
coefficients and loads are only required to agree almost everywhere. -/
theorem Solution.shift (a : Solution l ν x Z f g w U) (ho : IsOpen Ω)
    (hs : 0 ≤ s) (he : s+D ≤ T)
    (hy : Velocity D M Y) (hz : Y =ᵐ[time D] fun t => Z (s+t))
    (hf : ⇑f' =ᵐ[time D] fun t => f (s+t)) (hg : ⇑g' =ᵐ[time D] fun t => g (s+t)) :
    ∃ v : V Ω D, (⇑v =ᵐ[time D] fun t => w (s+t)) ∧
      Solution l ν (U s) Y f' g' v (fun t => U (s+t)) := by
  refine a.2.elim ?_
  intro L hl
  refine hl.elim ?_
  intro B hb
  have hL : Multiplies D Y (fun t => L (s+t)) := by
    filter_upwards [shift_ae hs he hb.1,hz] with t ht ht'
    rw [ht']
    exact ht
  refine (hL.transport hy ho).elim ?_
  intro C hc
  refine (shift_Lp hs he w).elim ?_
  intro v hv
  refine ⟨v,hv,?_,_,C,hL,hc,?_⟩
  · filter_upwards [shift_ae hs he a.1,hg] with t ht ht'
    rw [ht']
    exact ht
  exact Path.shift (F := source (wallMap Ω T ν) f g+B w)
    (G := source (wallMap Ω D ν) f' g'+C v) hb.2.2 hs he hv
    (shift_add hs he (x := source (wallMap Ω T ν) f g) (y := B w)
      (shift_source hs he hf hg ν) (shift_transport hs he hb.2.1 hc hv))
end SingleControl.Cone.Rough
