module

public import SingleControl.Theorems.StabilityLipschitz

/-! # Convergence in both trajectory norms for varying rough inputs -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set MeasureTheory Filter Topology LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {ι : Type*} {p : Filter ι} {x : ι → H Ω} {y : H Ω} {Z U : ι → ℝ → H Ω}
  {Y W : ℝ → H Ω} {w : ι → V Ω T} {v : V Ω T}
  {f : ι → Lp (H Ω) 2 (time T)} {F : Lp (H Ω) 2 (time T)}
  {g : ι → Lp (H1 Ω) 2 (time T)} {G : Lp (H1 Ω) 2 (time T)}

private theorem tendsto_of_norm_difference {E : Type*} [NormedAddCommGroup E]
    {u : ι → E} {u₀ : E} {d : ι → ℝ} (hd : Tendsto d p (𝓝 0))
    (he : ∀ i, ‖u i - u₀‖ ≤ d i) : Tendsto u p (𝓝 u₀) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun i => norm_nonneg (u i-u₀)) he hd)

/-- Simultaneous convergence of the energy trajectories. Only the drift
needs an independent uniform bound. The estimate uses the other three
bounds at the fixed limit data. -/
theorem solution_tendsto (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (a : ∀ i, Solution l ν (x i) (Z i) (f i) (g i) (w i) (U i))
    (b : Solution l ν y Y F G v W) (hz : ∀ i, Velocity T M (Z i)) (hy : Velocity T M Y)
    (hx : Tendsto x p (𝓝 y)) (hf : Tendsto f p (𝓝 F))
    (hd : Tendsto (fun i => ‖(hz i).distanceProfile hy‖) p (𝓝 0))
    (hg : Tendsto g p (𝓝 G)) :
    Tendsto (fun i => (a i).trajectory) p (𝓝 b.trajectory) ∧ Tendsto w p (𝓝 v) := by
  let R := max ‖y‖ (max ‖F‖ ‖G‖)
  obtain ⟨C,_,h⟩ := data_lipschitz dom hν hT l M R hM
  let D := fun i => C * (‖x i-y‖ + ‖f i-F‖ + ‖(hz i).distanceProfile hy‖ + ‖g i-G‖)
  have hD : Tendsto D p (𝓝 0) := by
    have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp hx).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hf)
    have h₂ := (h₁.add hd).add (tendsto_iff_norm_sub_tendsto_zero.mp hg)
    simpa only [zero_add,mul_zero] using h₂.const_mul C
  have he (i : ι) : ‖(a i).trajectory - b.trajectory‖ + ‖w i-v‖ ≤ D i :=
    h (a i) b (hz i) hy (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
      (le_max_of_le_right (le_max_right _ _))
  constructor
  · exact tendsto_of_norm_difference (u := fun i => (a i).trajectory) (u₀ := b.trajectory) hD
      fun i => (le_add_of_nonneg_right (norm_nonneg (w i-v))).trans (he i)
  · exact tendsto_of_norm_difference (u := w) (u₀ := v) hD
      fun i => (le_add_of_nonneg_left (norm_nonneg ((a i).trajectory - b.trajectory))).trans (he i)

/-- Pointwise convergence in the kinetic energy norm, including at T. -/
theorem solution_value_tendsto (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (a : ∀ i, Solution l ν (x i) (Z i) (f i) (g i) (w i) (U i))
    (b : Solution l ν y Y F G v W) (hz : ∀ i, Velocity T M (Z i)) (hy : Velocity T M Y)
    (hx : Tendsto x p (𝓝 y)) (hf : Tendsto f p (𝓝 F))
    (hd : Tendsto (fun i => ‖(hz i).distanceProfile hy‖) p (𝓝 0))
    (hg : Tendsto g p (𝓝 G)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun i => U i t) p (𝓝 (W t)) := by
  have h := (solution_tendsto dom hν hT hM a b hz hy hx hf hd hg).1.eval_const ⟨t,ht⟩
  exact (continuous_subtype_val.tendsto _).comp h

end SingleControl.Cone.Rough
