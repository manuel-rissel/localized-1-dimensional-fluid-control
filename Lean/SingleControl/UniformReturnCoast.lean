module
public import SingleControl.UniformReturnCharge

/-! A free leg followed by a compensating impulse. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}
variable {J : Type} [MetricSpace J] [CompactSpace J]
  {N A : C(J,ℝ)} {Y : Motion Ω} {Z Z' : Curve Ω J} {S s t ε δ : ℝ}
  {x y : X Ω}
variable {D : Data Ω} {B : Set (Solenoidal Ω)} {hl : 0 < l}
  {k : VelocityInterpolation Ω K}
variable {p : Curve Ω J} {j : Labels Ω l L R T J} {G : ℝ}

def residualCost (dom : Domain Ω Γ) (h c : ℝ) := ‖curlVelocity dom‖ * (c/h)

theorem residual_bound (dom : Domain Ω Γ) (hh : 0 < h)
    {ν : ℝ} {Q : Data Ω} {r : Scalar Ω}
    (hr : ‖h • (drift ν Q - r)‖ ≤ c) :
    ‖curlVelocity dom (r - drift ν Q)‖ ≤ residualCost dom h c := by
  apply ((curlVelocity dom).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [le_div_iff₀ hh,mul_comm,norm_sub_rev]
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hr

omit [CompactSpace J] in
theorem coast_error (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K) (hl : 0 < l)
    (hh : 0 < h) (hG : 0 ≤ G) (hst : Window T s t) (q : Parameters Ω l L R T)
    (x : Solenoidal Ω) (p : Curve Ω J) (j : J) (hd : D ∈ valid dom)
    (hv : ∀ u ∈ Icc s t, p.q (u,j) ∈ valid dom)
    (hg : ∀ d ∈ Icc 0 (t-s), Growth k q.ν G (state dom (p.coast D s d j)))
    (hr : ∀ d ∈ Icc 0 (t-s),
      ‖h • (drift q.ν (p.coast D s d j) - (p.r (s+d,j) - D.1))‖ ≤ c) :
    dist (idle dom hl s t q x + (t-s) • view dom D) (view dom (p.q (t,j))) ^ 2 ≤
      Real.exp ((t-s)*(h⁻¹ + G)) *
        (dist x (view dom (p.q (s,j))) ^ 2 + charge h (residualCost dom h c) s t q) := by
  let W := fun d => p.coast D s d j
  let r := fun d => p.r (s+d,j) - D.1
  have hW : Continuous W := (p.cont.comp
    ((continuous_const.add continuous_id).prodMk continuous_const)).sub
    (continuous_id.smul continuous_const)
  have hR : Continuous r := (p.slope.comp
    ((continuous_const.add continuous_id).prodMk continuous_const)).sub continuous_const
  have hD (d : ℝ) : HasDerivAt (fun v => (W v).1) (r d) d := p.coast_deriv D s d j
  have hV (d : ℝ) (hd' : d ∈ Icc 0 (t-s)) : W d ∈ valid dom :=
    (valid dom).sub_mem (hv _ ⟨le_add_of_nonneg_right hd'.1,by linarith [hd'.2]⟩)
      ((valid dom).smul_mem _ hd)
  obtain ⟨a,ha⟩ := idle_end dom hl hst q x
  have hf := shift_force hst.1 hst.2.1.le hst.2.2 q.mem
  have hm := required_mem dom q.ν (t-s) hW hR
  have ht := sub_nonneg.mpr hst.2.1.le
  have hk := track a (reference dom q.ν (t-s) hW hR hD hV) dom k hh hG hf hm hg ht
  have hc := square_mass hf (hf.sub hm) ht (C := residualCost dom h c) (by
    intro d hd'
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (residual_bound dom hh (hr d hd'))))
  rw [(part_cost q.mem hst).1] at hc
  have h₀ : view dom (W 0) = view dom (p.q (s,j)) := by
    unfold W
    rw [Curve.coast,add_zero,view_sub,view_smul,zero_smul,sub_zero]
  have h₁ : view dom (W (t-s)) = view dom (p.q (t,j)) - (t-s) • view dom D := by
    unfold W
    rw [Curve.coast,add_sub_cancel,view_sub,view_smul]
  rw [ha] at hk
  have e (x y z : Solenoidal Ω) : dist (x + y) z = dist x (z-y) := by
    rw [dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub]
  rw [e,← h₁,← h₀,dist_eq_norm,dist_eq_norm]
  exact hk.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hc hh.le)) (Real.exp_pos _).le)

omit [CompactSpace J] in
theorem coast_step (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K) (hl : 0 < l)
    (hh : 0 < h) (hG : 0 ≤ G) (hst : Window T s t)
    (hB : IsCompact B) (hM : 0 < M) (hj : Matches j N B M)
    (hd : D ∈ valid dom) (hz : view dom D ∈ translations dom w hl L R T)
    (hv : ∀ u ∈ Icc s t, ∀ j, p.q (u,j) ∈ valid dom)
    (hg : ∀ d ∈ Icc 0 (t-s), ∀ i, Growth k (N i) G (state dom (p.coast D s d i)))
    (hr : ∀ d ∈ Icc 0 (t-s), ∀ i,
      ‖h • (drift (N i) (p.coast D s d i) - (p.r (s+d,i) - D.1))‖ ≤ c) :
    Moves (clock dom w hl L R T) B M s t (target dom j p s) (target dom j p t)
      ((t-s)*(h⁻¹ + G)) (charge h (residualCost dom h c) s t) := by
  apply Moves.step hB hM hst hz (ContinuousMap.const ℝ (t-s))
  intro α hα q x hx y
  apply coast_error dom k hl hh hG hst q y p (j α q x) hd (fun _ hu => hv _ hu _)
  · intro d hd'
    rw [← hj α hα q x hx]
    exact hg d hd' _
  intro d hd'
  rw [← hj α hα q x hx]
  exact hr d hd' _

end Bounded
end SingleControl.UniformReturn
