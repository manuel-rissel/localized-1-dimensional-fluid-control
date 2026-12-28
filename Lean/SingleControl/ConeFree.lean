module
public import SingleControl.ConeStability
public import SingleControl.ConeLimitPaths

/-! # Existence for all square-integrable loads in the dual space -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

theorem bounded_zero : Bounded (0 : V Ω T →L[ℝ] Load Ω T) 0 := by
  intro w
  filter_upwards [Lp.coeFn_zero (X Ω →L[ℝ] ℝ) 2 (time T)] with t h
  intro z
  change |(0 : Load Ω T) t z| ≤ _
  rw [h,Pi.zero_apply,zero_apply,abs_zero,zero_mul,zero_mul]

theorem path_solves (h : Path l ν x w F U) : Solves l ν x 0 F w := by
  refine ⟨U,?_⟩
  have hz : (0 : V Ω T →L[ℝ] Load Ω T) w = 0 := rfl
  rw [hz,add_zero]
  exact h

theorem no_drift (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (l : VelocityInterpolation Ω K) (hx : x ∈ Solenoidal Ω)
    (F : Load Ω T) : ∃ w U, Path l ν x w F U := by
  classical
  choose f hf using fun n : ℕ => (body_dense (T := T) h).exists_dist_lt F
    (show 0 < 1/((n:ℝ)+1) by positivity)
  let g (n) := body Ω T (f n)
  have hg : Tendsto g atTop (𝓝 F) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun n : ℕ => 1/((n:ℝ)+1)) (fun _ => dist_nonneg) (fun n => ?_) ?_
    · rw [dist_comm]
      exact (hf n).le
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hb (n) : ‖g n‖ ≤ ‖F‖+1 := by
    have h₁ : 1 / ((n:ℝ)+1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    have h₂ : dist (g n) F < 1 := (dist_comm _ _).trans_lt ((hf n).trans_le h₁)
    rw [dist_eq_norm] at h₂
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add h₂.le le_rfl).trans_eq (add_comm _ _))
  choose u Z hz using fun n => body_solution h hν hT l hx (f n) (Lp.memLp (f n)) (body_eq (f n))
  have hu (n) := path_solves (hz n)
  obtain ⟨P,L,_,hL,hb'⟩ := constants h hT.le hν l x 0 (‖F‖+1)
  have hc (n) := hb' _ bounded_zero _ (hb n) _ (hu n)
  have hu' : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq _ (div_pos hε hL)
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    apply ((hc j).2.2 _ _ (hu i)).trans_lt
    rw [← dist_eq_norm]
    exact (lt_div_iff₀' hL).mp (hN i hi j hj)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hu'
  exact ⟨w,closed h hT.le hx hg hw
    (fun n => (hc n).2.1) (fun n => ⟨Z n,hz n⟩)⟩

end SingleControl.Cone.Rough
