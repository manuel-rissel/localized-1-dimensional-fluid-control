module

public import SingleControl.PulseFixedRate
import Mathlib.Tactic.Positivity

/-!
# Continuity of regular load terms under variation of the data
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough

set_option maxHeartbeats 1600000

theorem vary_load {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {M : ℝ} {u : ℕ → E} {w : E}
    {A : ℕ → G} {F : G} {D : ℕ → E →L[ℝ] G} {B : E →L[ℝ] G}
    (hD : Tendsto D atTop (𝓝 B)) (hA : Tendsto A atTop (𝓝 F))
    (hb : ∀ n, ‖u n‖ ≤ M) (hg : ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L w)))
    (L : G →L[ℝ] ℝ) :
    Tendsto (fun n => L (A n + D n (u n))) atTop (𝓝 (L (F + B w))) := by
  have h : Tendsto (fun n => (D n - B) (u n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ((D n - B).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)))
    simpa using (hD.sub_const B).norm.mul_const M
  have hd := L.continuous.continuousAt.tendsto.comp (hA.add h)
  have he := hd.add (hg (L.comp B))
  simpa only [Function.comp_apply,ContinuousLinearMap.comp_apply,
    sub_apply, map_add,map_sub,map_zero,add_zero,add_assoc,sub_add_cancel] using he

variable {Ω Γ : Set Plane} {T M : ℝ}

theorem vary_rough_load (dom : Domain Ω Γ) {u : ℕ → V Ω T} {w : V Ω T}
    {A : ℕ → Load Ω T} {F : Load Ω T} {D : ℕ → V Ω T →L[ℝ] Load Ω T}
    {B : V Ω T →L[ℝ] Load Ω T}
    (hD : Tendsto D atTop (𝓝 B)) (hA : Tendsto A atTop (𝓝 F))
    (hb : ∀ n, ‖(curl Ω).compLpL 2 (time T) (u n)‖ ≤ M)
    (hg : ∀ L : V Ω T →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L w)))
    (L : Load Ω T →L[ℝ] ℝ) :
    Tendsto (fun n => L (A n + D n (u n))) atTop (𝓝 (L (F + B w))) := by
  have hi : 0 ≤ inverseNorm dom := by unfold inverseNorm; positivity
  exact vary_load (E := V Ω T) (G := Load Ω T) (u := u) (w := w) (M := inverseNorm dom*M) hD hA (fun n => (inverse_time dom _).trans (mul_le_mul_of_nonneg_left (hb n) hi)) hg L

end SingleControl.Pulse.Cartesian
