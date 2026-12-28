module
public import SingleControl.ConeFree
public import SingleControl.ConeCauchy

/-! # Well-posedness of the velocity equation with a bounded drift -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

theorem picard (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (B : V Ω T →L[ℝ] Load Ω T) (F : Load Ω T) :
    ∃ u Z, Picard l ν x B F u Z := by
  classical
  choose A g ha using fun v => no_drift h hν hT l hx (F+B v)
  let u : ℕ → V Ω T := Nat.rec 0 (fun _ v => A v)
  let Z : ℕ → ℝ → H Ω := Nat.rec 0 (fun n _ => g (u n))
  exact ⟨u,Z,rfl,rfl,fun n => ha (u n)⟩

/-- Solve the equation in $C_tH$ and $L^2_tV$ with an arbitrary
square-integrable external load in the dual of $V$. -/
theorem exists_path (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (hB : Bounded B M) (F : Load Ω T) : ∃ w, Solves l ν x B F w := by
  obtain ⟨u,Z,p⟩ := picard h hν hT l hx B F
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (p.cauchy h hT.le hν hB)
  obtain ⟨P,hP,hb⟩ := p.bounded h hT.le hν hB
  have he (n : ℕ) : ∀ᵐ t ∂time T, ‖val Ω (u (n+1) t)‖ ≤ √P := by
    filter_upwards [(p.step n).agrees,ae_restrict_mem measurableSet_Icc] with t ht ht'
    have hc := (cost_floor (δ_pos h hν) (u (n+1)) 0 (Z (n+1)) 0 ht'.1).trans
      ((hb (n+1)).2 t ht')
    rw [Pi.zero_apply,sub_zero,ht] at hc
    exact Real.le_sqrt_of_sq_le hc
  have hF : Tendsto (fun n => F+B (u n)) atTop (𝓝 (F+B w)) :=
    ((B.continuous.tendsto _).comp hw).const_add F
  have hu : Tendsto (fun n => u (n+1)) atTop (𝓝 w) := hw.comp (tendsto_add_atTop_nat 1)
  exact ⟨w,closed h hT.le hx hF hu he (fun n => ⟨Z (n+1),p.step n⟩)⟩

theorem unique (a : Path l ν x w (F+B w) U)
    (b : Path l ν x v (F+B v) W) (h : Domain Ω Γ) (hν : 0 < ν)
    (hB : Bounded B M) : EqOn U W (Icc 0 T) ∧ w = v := by
  have he : EqOn U W (Icc 0 T) := by
    intro t ht
    have hp := a.compare b h hν hB t ht
    have h₀ : ‖(0 : H Ω)‖ = 0 := norm_zero
    have h₁ : ‖(0 : Load Ω T)‖ = 0 := norm_zero
    rw [sub_self,sub_self,h₀,h₁,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,add_zero,mul_zero] at hp
    have hi := (cost_floor (δ_pos h hν) w v U W ht.1).trans hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (U t - W t)]))
  refine ⟨he,Lp.ext ?_⟩
  filter_upwards [a.agrees,b.agrees,ae_restrict_mem measurableSet_Icc] with t ha hb ht
  exact val_injective h.isOpen (ha.symm.trans ((he ht).trans hb))

end SingleControl.Cone.Rough
