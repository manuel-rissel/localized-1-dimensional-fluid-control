module
public import SingleControl.ConeLoad

/-! # The integrated velocity equation in scalar modes -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 480000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

theorem interval_congr {f g : ℝ → ℝ} (he : f =ᵐ[time T] g)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ r in (0:ℝ)..t, f r) = ∫ r in (0:ℝ)..t, g r := by
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  exact ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) he

theorem lift_ae {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : E →L[ℝ] W) (f : Lp E 2 (time T)) :
    ⇑(lift T A f) =ᵐ[time T] fun r => A (f r) := A.coeFn_compLpL f

theorem body_eq (F : Lp (H Ω) 2 (time T)) :
    ∀ᵐ t ∂time T, body Ω T F t = testPair (val Ω) (F t) := by
  exact lift_ae (testPair (val Ω)) F

theorem body_rhs (f : ℝ → H Ω) (l : VelocityInterpolation Ω K)
    (ν : ℝ) (u : ℝ → X Ω) (he : ⇑w =ᵐ[time T] u) (z : X Ω)
    (hg : ∀ᵐ t ∂time T, G t = testPair (val Ω) (f t)) :
    (fun r => velocityRHS l ν f u r z) =ᵐ[time T] (fun r => rhs l ν w G r z) := by
  filter_upwards [he,hg] with r hr hb
  simp only [rhs,Pi.add_apply,add_apply,hb,velocityRHS_apply,hr,Pi.zero_apply,inner_zero_right]
  change _ = _ + ⟪val Ω z,f r⟫_ℝ
  abel

theorem body_path (l : VelocityInterpolation Ω K)
    (f : ℝ → H Ω) (a : EnergyVelocity Ω ν T x f)
    (he : ⇑w =ᵐ[time T] a.w) (hg : ∀ᵐ t ∂time T, G t = testPair (val Ω) (f t)) :
    Path l ν x w G a.U := by
  refine ⟨a.continuous,a.initial,a.tangent,a.agrees.trans ?_,?_⟩
  · exact he.symm.mono fun _ h => congrArg (val Ω) h
  · intro t ht z
    exact (a.equation l t ht z).trans
      (congrArg (⟪val Ω z,x⟫_ℝ + ·) (interval_congr (body_rhs f l ν a.w he z hg) ht))

/-- In the absence of a drift every body force gives a solution for
its corresponding dual load. -/
theorem body_solution (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (f : ℝ → H Ω) (hf : MemLp f 2 (time T))
    (hg : ∀ᵐ t ∂time T, G t = testPair (val Ω) (f t)) :
    ∃ w U, Path l ν x w G U := by
  obtain ⟨a⟩ := h.exists_energy_velocity hT hν x hx f hf
  let w : V Ω T := a.energy.toLp a.w
  have he : ⇑w =ᵐ[time T] a.w := a.energy.coeFn_toLp
  exact ⟨w,a.U,body_path l f a he hg⟩

def evaluate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) : Lp (E →L[ℝ] ℝ) 2 (time T) →L[ℝ] Lp ℝ 2 (time T) :=
  lift T (ContinuousLinearMap.apply ℝ ℝ z)

theorem eval_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) (F : Lp (E →L[ℝ] ℝ) 2 (time T)) :
    ⇑(evaluate z F) =ᵐ[time T] fun r => F r z :=
  lift_ae (ContinuousLinearMap.apply ℝ ℝ z) F

theorem rhs_integral (h : Domain Ω Γ) (m : DirichletModes Ω) (l : VelocityInterpolation Ω K)
    (ν : ℝ) (F : Load Ω T) (w : V Ω T) {E : ℝ}
    (hb : ∀ᵐ t ∂time T, ‖val Ω (w t)‖ ≤ E)
    (i : m.ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ r in (0:ℝ)..t, rhs l ν w F r (h.modeJet m i)) =
    (∫ r in (0:ℝ)..t, h.modalRHS m l ν 0 i w hb r) +
      (∫ r in (0:ℝ)..t, evaluate (h.modeJet m i) F r) := by
  have hi (u : Lp ℝ 2 (time T)) : IntervalIntegrable u volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set ((Lp.memLp u).integrable (by norm_num))
        (Icc_subset_Icc_right ht.2))
  rw [← intervalIntegral.integral_add (hi _) (hi _)]
  apply interval_congr _ ht
  filter_upwards [h.modalRHS_ae m l ν 0 i w hb,eval_ae (h.modeJet m i) F,
    Lp.coeFn_zero (H Ω) 2 (time T)] with r hm he hz
  simp only [rhs,Pi.add_apply,add_apply,velocityRHS_apply,hm,he,hz,Pi.zero_apply,inner_zero_right]
  abel

end SingleControl.Cone.Rough
