module
public import SingleControl.UniformReturnPair

/-! The exponent of a round trip stays bounded as its duration vanishes.
After prescribing the residual tolerance the squared forcing cost becomes
uniformly small across the entire force ball. -/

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
variable {p : Curve Ω J} {j : Labels Ω l L R T J} {H₀ : ℝ}
  {U : ℝ × J → Data Ω} {P : ℝ → Data Ω}
variable {f g u₀ : Family Ω l L R T} {r : ℝ}

def gain (S H₀ : ℝ) := Real.sqrt (Real.exp (2*S*(2*H₀+2)))

theorem gain_pos (S H₀ : ℝ) : 0 < gain S H₀ := by unfold gain; positivity

theorem expense_bound (h₀ : 0 ≤ H₀) (hh : 0 < h) (ht : b-a ≤ 2*S*h) :
    Real.exp (expense h H₀ a b) ≤ gain S H₀ ^ 2 := by
  rw [gain,Real.sq_sqrt (Real.exp_pos _).le,Real.exp_le_exp,expense,rate]
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
  field_simp
  ring

theorem charge_bound (dom : Domain Ω Γ) (hh : 0 < h) (hab : Window T a b)
    (ht : b-a ≤ 2*S*h) (q : Parameters Ω l L R T) :
    charge h (residualCost dom h c) a b q ≤
      2*h*R^2 + 4*S*(‖curlVelocity dom‖*c)^2 := by
  rw [charge,residualCost]
  have he := (part_cost q.mem hab).2.trans q.mass
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add he (mul_le_mul_of_nonneg_right ht (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))
    hh.le).trans_eq ?_
  field_simp
  ring

theorem small_charge (dom : Domain Ω Γ) (S R : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in 𝓝 0, 2*h*R^2 + 4*S*(‖curlVelocity dom‖*c)^2 < δ^2 := by
  let f := fun c : ℝ => 4*S*(‖curlVelocity dom‖*c)^2
  have hF : Continuous f := by unfold f; fun_prop
  have hf : f 0 < δ^2 := by simpa [f] using (sq_pos_of_pos hδ)
  obtain ⟨c,hc,hc'⟩ := ((hF.continuousAt.eventually
    (gt_mem_nhds hf)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)) |>.and
      eventually_mem_nhdsWithin).exists
  refine ⟨c,hc',?_⟩
  have hg : Continuous (fun h => 2*h*R^2 + f c) := by fun_prop
  exact hg.continuousAt.eventually (gt_mem_nhds (by simpa only [mul_zero,zero_mul,zero_add] using hc))

theorem Ride.follow (p : Ride dom w hl B M h H₀ c a b f g)
    (h₀ : 0 ≤ H₀) (hh : 0 < h) (hab : a ≤ b) (hb : b ≤ T)
    (ht : b-a ≤ 2*S*h) (hδ : 0 < δ)
    (hc : 2*h*R^2 + 4*S*(‖curlVelocity dom‖*c)^2 < δ^2)
    (hr : Window T r a) (hu : Covered (clock dom w hl L R T) r a B M u₀) :
    ∃ u, Covered (clock dom w hl L R T) r b B M u ∧
      ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters Ω l L R T, ∀ x ∈ B,
        dist (u α q x) (g α q x) ≤
          gain S H₀ * (dist (u₀ α q x) (f α q x) + δ) := by
  obtain ⟨u,hu,hp⟩ := p r hr u₀ hu
  refine ⟨u,hu,fun α hα q x hx => ?_⟩
  have he : charge h (residualCost dom h c) a b q ≤ δ^2 := by
    rcases hab.eq_or_lt with rfl | hlt
    · simpa only [charge,intervalIntegral.integral_same,sub_self,zero_mul,add_zero,mul_zero]
        using (sq_nonneg δ)
    exact (charge_bound dom hh ⟨hr.1.trans hr.2.1.le,hlt,hb⟩ ht q).trans hc.le
  apply le_of_sq_le_sq _ (mul_nonneg (gain_pos _ _).le (add_nonneg dist_nonneg hδ.le))
  rw [mul_pow]
  refine (hp α hα q x hx).trans (mul_le_mul (expense_bound h₀ hh ht) ?_
    (add_nonneg (sq_nonneg _) (charge_nonneg hh hab q)) (sq_nonneg _))
  have hn : 0 ≤ dist (u₀ α q x) (f α q x) := dist_nonneg
  exact (add_le_add le_rfl he).trans (by nlinarith only [mul_nonneg hn hδ.le])

end Bounded
end SingleControl.UniformReturn
