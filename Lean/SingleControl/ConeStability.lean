module
public import SingleControl.ConeBound

/-! # Bounds for the velocity and strong trajectory on bounded loads -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

/-- A comparison at arbitrary times with the coefficient computed
on the full reference trajectory. -/
theorem Path.compare (a : Path l ν x w (F+B w) U)
    (b : Path l ν y v (G+B v) W) (h : Domain Ω Γ) (hν : 0 < ν)
    (hB : Bounded B M) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖U t - W t‖^2 + δ h ν * (∫ r in (0:ℝ)..t, ‖w r - v r‖^2) ≤
    Real.exp (2/δ h ν * M^2*T + 4*K^2/ν * ‖v‖^2) *
      (‖x-y‖^2 + 2/δ h ν * ‖F-G‖^2) := by
  have hδ := δ_pos h hν
  exact (a.estimate b h hν hB t ht).trans
    (mul_le_mul_of_nonneg_right (factor_le h K hν M v t ht) (by positivity))

theorem Solves.bound (a : Solves l ν x B F w) (b : Solves l ν y B G v)
    (h : Domain Ω Γ) (hT : 0 ≤ T) (hν : 0 < ν) (hB : Bounded B M) :
    δ h ν * ‖w-v‖^2 ≤ Real.exp (2/δ h ν * M^2*T + 4*K^2/ν * ‖v‖^2) *
      (‖x-y‖^2 + 2/δ h ν * ‖F-G‖^2) := by
  obtain ⟨U,ha⟩ := a
  obtain ⟨W,hb⟩ := b
  have he : (∫ r in (0:ℝ)..T, ‖w r - v r‖^2) = ‖w-v‖^2 := by
    rw [intervalIntegral.integral_of_le hT,Lp.norm_sq_eq_integral_norm_sq,
      integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (Lp.coeFn_sub w v)] with r hr
    rw [hr,Pi.sub_apply]
  rw [← he]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans
    (ha.compare hb h hν hB T ⟨hT,le_rfl⟩)

private theorem norm_zero_V (E : Type) [NormedAddCommGroup E] : ‖(0:E)‖ = 0 := norm_zero

private theorem scalar_bound {d A u U z g r k : ℝ}
    (hd : 0 < d) (hu : 0 ≤ u) (hU : u ≤ U) (hk : 0 ≤ k)
    (hz : d*z^2 ≤ Real.exp (A + k*u^2) * ((0:ℝ)^2 + 2/d*g^2)) (hg : 0 ≤ g)
    (hr : r = √(Real.exp (A+k*U^2)*(2/d)/d)) :
    z ≤ r * g := by
  subst r
  have h₀ : d*z^2 ≤ Real.exp (A+k*U^2)*(2/d * g^2) := by
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hU 2) hk)))
        (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀' hd,mul_assoc]
  exact h₀
/-- One constant works on a bounded set of loads for every drift
satisfying the specified pointwise bound. -/
theorem constants (h : Domain Ω Γ) (hT : 0 ≤ T) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (x : H Ω) (M R : ℝ) :
    ∃ P L : ℝ, 0 < P ∧ 0 < L ∧
    ∀ B : V Ω T →L[ℝ] Load Ω T, Bounded B M →
    ∀ G : Load Ω T, ‖G‖ ≤ R → ∀ v : V Ω T, Solves l ν x B G v →
      ‖v‖ ≤ P ∧ (∀ᵐ t ∂time T, ‖val Ω (v t)‖ ≤ P) ∧
      ∀ (F : Load Ω T) (w : V Ω T), Solves l ν x B F w → ‖w-v‖ ≤ L * ‖F-G‖ := by
  let d := δ h ν
  have hd : 0 < d := δ_pos h hν
  let Q := Real.exp (2/d*M^2*T) * (‖x‖^2 + 2/d * R^2)
  have hq : 0 ≤ Q := by unfold Q; positivity
  let P := √(Q/d) + √Q + 1
  let A := Real.exp (2/d*M^2*T + 4*K^2/ν * P^2)
  have hA : 0 < A := Real.exp_pos _
  let L := √(A*(2/d)/d)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨P,L,by unfold P; positivity,hL,?_⟩
  intro B hB G hG v hv
  have he : Real.exp (2/d*M^2*T) * (‖x‖^2 + 2/d * ‖G‖^2) ≤ Q :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hG 2) (by positivity))) (Real.exp_pos _).le
  have h0 : ‖(0 : V Ω T)‖ = 0 := norm_zero_V (V Ω T)
  have hp : ‖v‖ ≤ P := by
    have h₀ := hv.bound (solves_zero l ν B) h hT hν hB
    simp only [sub_zero,h0,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h₀
    have h₁ : ‖v‖^2 ≤ Q/d := (le_div_iff₀' hd).mpr (h₀.trans he)
    have h₂ := Real.sqrt_le_sqrt h₁
    rw [Real.sqrt_sq (norm_nonneg v)] at h₂
    exact h₂.trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one))
  refine ⟨hp,?_,?_⟩
  · obtain ⟨U,ha⟩ := hv
    obtain ⟨Z,hz⟩ := show ∃ Z : ℝ → H Ω, Z = 0 ∧ Path l ν 0 (0 : V Ω T) (0+B 0) Z from
      ⟨0,rfl,by rw [B.map_zero,add_zero]; exact path_zero l ν T⟩
    rcases hz with ⟨rfl,hz⟩
    filter_upwards [ha.agrees,ae_restrict_mem measurableSet_Icc] with t ht ht'
    have h₀ := ha.compare hz h hν hB t ht'
    have hi : 0 ≤ ∫ r in (0:ℝ)..t, ‖v r - (0 : V Ω T) r‖^2 :=
      intervalIntegral.integral_nonneg ht'.1 (fun _ _ => sq_nonneg _)
    have h₁ := (le_add_of_nonneg_right (mul_nonneg (δ_pos h hν).le hi)).trans h₀
    simp only [Pi.zero_apply,sub_zero,h0,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h₁
    have h₂ := Real.sqrt_le_sqrt (h₁.trans he)
    rw [Real.sqrt_sq (norm_nonneg (U t)),ht] at h₂
    exact h₂.trans ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one))
  · intro F w hw
    have h₀ := hw.bound hv h hT hν hB
    have hz : ‖(0 : H Ω)‖ = 0 := norm_zero
    rw [sub_self,hz] at h₀
    exact scalar_bound hd (norm_nonneg v) hp (by positivity : 0 ≤ 4*K^2/ν)
      h₀ (norm_nonneg (F-G)) rfl

end SingleControl.Cone.Rough
