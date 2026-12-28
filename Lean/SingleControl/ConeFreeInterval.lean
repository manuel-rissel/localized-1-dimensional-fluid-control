module
public import SingleControl.ConeDataStability
public import Boundary.TimeRestart
public import Boundary.StrongEvolution
public import Boundary.TerminalValue

/-! # Restart on intervals with no wall inputs -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 700000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

open Planar.ArcControl
variable {c : Arcs Ω Γ} {h : Domain Ω Γ} {f : Lp (H Ω) 2 (time T)} {g g' : Lp (H1 Ω) 2 (time T)}
variable {Z : ℝ → H Ω} {L : ℝ → Scalar Ω →L[ℝ] H Ω}
  {ψ : Plane → ℝ} {z : X Ω}
variable {s b : ℝ}

private theorem integrable_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ → E →L[ℝ] ℝ} (hd : MemLp D 2 (time T)) (z : E) :
    IntegrableOn (fun r => D r z) (Icc 0 T) :=
  (hd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ z)).integrable (by norm_num)

theorem Path.free (a : Path l ν x w F U)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b ≤ T) (f : Lp (H Ω) 2 (time T))
    (he : ∀ᵐ t ∂volume.restrict (Icc s b), F t = testPair (val Ω) (f t)) :
    ∃ r : EnergyVelocity Ω ν (b-s) (U s) (fun t => f (s+t)),
      r.U = (fun t => U (s+t)) ∧ r.w = (fun t => w (s+t)) := by
  have hsub : Icc s b ⊆ Icc 0 T := Icc_subset_Icc hs hb
  have hm : MapsTo (fun t => s+t) (Icc 0 (b-s)) (Icc s b) := by
    rintro t ⟨h₀,h₁⟩
    exact ⟨le_add_of_nonneg_right h₀,by linarith⟩
  have hμ := EnergyVelocity.restart_measure s b
  refine ⟨{
    U := fun t => U (s+t)
    w := fun t => w (s+t)
    continuous := a.continuous.comp (continuous_const.add continuous_id).continuousOn
      (fun _ ht => hsub (hm ht))
    initial := by rw [add_zero]
    tangent := fun _ ht => a.tangent _ (hsub (hm ht))
    energy := ((Lp.memLp w).mono_measure (Measure.restrict_mono_set _ hsub)).comp_measurePreserving hμ
    agrees := hμ.quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae_restrict_of_subset hsub a.agrees)
    equation := ?_ }, rfl, rfl⟩
  intro K' l' t ht z
  let p := fun r => rhs l ν w F r z
  have hi : IntegrableOn p (Icc 0 T) := integrable_test (E := X Ω) a.dual z
  have hi₀ : IntervalIntegrable p volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
      (hi.mono_set (Icc_subset_Icc_right (hsb.trans hb)))
  have hi₁ : IntervalIntegrable p volume s (s+t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hm ht).1).mpr
      (hi.mono_set (Icc_subset_Icc hs (hsub (hm ht)).2))
  have hi₂ : ⟪val Ω z,U (s+t)⟫_ℝ = ⟪val Ω z,U s⟫_ℝ +
      ∫ r in (0:ℝ)..t, p (s+r) := by
    rw [a.equation _ (hsub (hm ht)),a.equation _ ⟨hs,hsb.trans hb⟩,
      intervalIntegral.integral_comp_add_left,add_zero,add_assoc]
    exact congrArg (⟪val Ω z,x⟫_ℝ + ·)
      (intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁).symm
  refine hi₂.trans (congrArg (⟪val Ω z,U s⟫_ℝ + ·) (interval_congr ?_ ht))
  filter_upwards [hμ.quasiMeasurePreserving.ae he] with r hr
  change rhs l ν w F (s+r) z = velocityRHS l' ν f w (s+r) z
  rw [velocityRHS_indep l' l]
  simp only [rhs,Pi.add_apply,add_apply,hr,velocityRHS_apply,Pi.zero_apply,inner_zero_right]
  change _ + ⟪val Ω z,f (s+r)⟫_ℝ = _
  abel

theorem Transported.zero (ha : Transported B L) (hl : Multiplies T Z L)
    (w : V Ω T) :
    ∀ᵐ r ∂time T, Z r = 0 → ∀ z, B w r z = 0 := by
  filter_upwards [ha w,hl] with r hr hm
  intro hz z
  have he : L r (curl Ω (w r)) = 0 := by
    apply Lp.ext
    filter_upwards [hm (curl Ω (w r)),Lp.coeFn_zero Vec 2 (volume.restrict Ω)]
      with y hy hy'
    rw [hy,hz,hy',Pi.zero_apply,smul_zero]
  exact (hr z).trans (by rw [he,map_zero,inner_zero_right,neg_zero])

theorem wall_off (ha : Transported B L) (hl : Multiplies T Z L)
    (w : V Ω T) (f : Lp (H Ω) 2 (time T)) (g : Lp (H1 Ω) 2 (time T)) (ν : ℝ) :
    ∀ᵐ r ∂time T, Z r = 0 → g r = 0 →
      (source (wallMap Ω T ν) f g+B w : Load Ω T) r = testPair (val Ω) (f r) := by
  filter_upwards [ha.zero hl w,wallMap_ae ν g,body_eq f,
    Lp.coeFn_add (body Ω T f) (wallMap Ω T ν g),
    Lp.coeFn_add (source (wallMap Ω T ν) f g) (B w)] with r h₁ h₂ h₃ h₄ h₅
  intro hz hg
  refine h₅.trans ?_
  change source (wallMap Ω T ν) f g r + B w r = _
  have hz' : B w r = 0 := ContinuousLinearMap.ext (h₁ hz)
  rw [hz',add_zero]
  refine h₄.trans ?_
  change body Ω T f r + wallMap Ω T ν g r = _
  have hg' : wallMap Ω T ν g r = 0 := by
    refine ContinuousLinearMap.ext fun z => ?_
    exact (h₂ z).trans (by rw [hg,inner_zero_right,mul_zero]; rfl)
  rw [hg',add_zero,h₃]

/-- Starting from the continuous value at any time, recover a free
evolution on any subsequent interval where both inputs vanish. -/
theorem Solution.restart (a : Solution l ν x Z f g w U)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b ≤ T)
    (hz : ∀ᵐ r ∂volume.restrict (Icc s b), Z r = 0)
    (hg : ∀ᵐ r ∂volume.restrict (Icc s b), g r = 0) :
    ∃ r : EnergyVelocity Ω ν (b-s) (U s) (fun t => f (s+t)),
      r.U = (fun t => U (s+t)) ∧ r.w = (fun t => w (s+t)) := by
  refine a.2.elim ?_
  intro L hl
  refine hl.elim ?_
  intro B hB
  refine Path.free (F := source (wallMap Ω T ν) f g+B w) hB.2.2 hs hsb hb f ?_
  filter_upwards [hz,hg,ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs hb)
    (wall_off hB.2.1 hB.1 w f g ν)] with r hr hr' he using he hr hr'

/-- On a free interval the tangent velocity has a continuous H¹
representative at every strictly positive time after restart. -/
theorem Solution.smoothing (a : Solution l ν x Z f g w U)
    (h : Domain Ω Γ) (hν : 0 < ν)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b ≤ T)
    (hz : ∀ᵐ r ∂volume.restrict (Icc s b), Z r = 0)
    (hg : ∀ᵐ r ∂volume.restrict (Icc s b), g r = 0) :
    (∀ t ∈ Ioc s b, val Ω (strongValue Ω (U t)) = U t) ∧
      ContinuousOn (fun t => strongValue Ω (U t)) (Ioc s b) := by
  obtain ⟨r,hr,_⟩ := a.restart hs hsb hb hz hg
  have he := h.strong_evolution hν
  have hf : MemLp (fun t => f (s+t)) 2 (time (b-s)) :=
    ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc hs hb)))
      |>.comp_measurePreserving (EnergyVelocity.restart_measure s b)
  have hm : MapsTo (fun t => t-s) (Ioc s b) (Ioc 0 (b-s)) :=
    fun _ ht => ⟨sub_pos.mpr ht.1,sub_le_sub_right ht.2 _⟩
  constructor
  · intro t ht
    have hh := r.strong_value h he hf _ (hm ht)
    simpa only [hr,add_sub_cancel] using hh
  refine ((r.strong_continuous h he hf).comp
    (continuous_id.sub continuous_const).continuousOn hm).congr ?_
  intro t _
  simp only [Function.comp_apply,hr,Pi.sub_apply,id_eq,add_sub_cancel]
end SingleControl.Cone.Rough
