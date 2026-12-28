module
public import SingleControl.LabelChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single choice of relative tube width controls all accumulated errors -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}
variable {Y Z} {b b' t' q M M' N ρ ρ' B ε η ι : ℝ} {H I : Set Plane}
  {a : Plane → ℝ → Plane} {x y z : Scalar Ω}


structure Mesh (T r d L N σ q η : ℝ) (n : ℕ) : Prop where
  width_pos : 0 < σ
  narrow : σ ≤ r
  unit : σ ≤ 1
  positive : 0 < q
  clearance : q ≤ d
  duration : n*(σ^3*gain) = T
  reserve : 0 < r-n*(2*(L*q))
  energy : (n:ℝ)*(2*q) ≤ η
  uniform : (n:ℝ)*toll N L q ≤ η

theorem choose_mesh (hT : 0 < T) (hr : 0 < r) (hd : 0 < d) (he : 0 < η) (L N : ℝ) :
    ∃ θ > 0, ∀ᶠ n : ℕ in atTop,
      Mesh T r d L N (width T n) (θ * width T n ^ 3) η n := by
  have h (c : ℝ) {s : ℝ} (hs : 0 < s) : ∀ᶠ w : ℝ in 𝓝[>] 0, c*w < s := by
    have ht : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact (ht.const_mul c).eventually (gt_mem_nhds (show c*0 < s by simpa using hs))
  obtain ⟨θ,hθ,ha,hb,hc⟩ := ((show ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ from self_mem_nhdsWithin).and
    ((h (2*L*(T/gain)) hr).and ((h (2*(T/gain)) he).and
      (h (2*(N*L+1)*(T/gain)) he)))).exists
  have hp : 0 < θ := hθ
  have hw : Tendsto (fun n => θ * width T n ^ 3) atTop (𝓝 0) := by
    simpa using ((width_zero T).pow 3).const_mul θ
  refine ⟨θ,hp,?_⟩
  filter_upwards [eventually_gt_atTop 0,(width_zero T).eventually (gt_mem_nhds hr),
    (width_zero T).eventually (gt_mem_nhds zero_lt_one),hw.eventually (gt_mem_nhds hd)]
    with n hn hn' h₁ h₂
  have hs := width_pos hT hn
  refine ⟨hs,hn'.le,h₁.le,by positivity,h₂.le,?_,sub_pos.mpr ?_,?_,?_⟩
  · rw [← mul_assoc,calibration hT hn,div_mul_cancel₀ _ gain_pos.ne']
  · rw [← calibration hT hn] at ha
    apply lt_of_eq_of_lt _ ha; ring
  · rw [← calibration hT hn] at hb
    apply le_trans _ hb.le; exact le_of_eq (by ring)
  · rw [← calibration hT hn] at hc
    apply le_trans _ hc.le; exact le_of_eq (by unfold toll; ring)

end SingleControl.Reversal
