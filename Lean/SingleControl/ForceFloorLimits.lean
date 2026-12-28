module
public import SingleControl.ForceFloorIncrement

/-! # Both squared norm limits, including mixed terms with fixed terminal errors -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
open Planar.ArcControl
open scoped ContDiff
variable {c : Arcs Ω Γ} {p : Densities c} {φ α : ℝ → ℝ} {F G : ℝ → H Ω}
  {x : H Ω} {s b t : ℝ}

variable {R : ℝ} {y : X Ω} {z : ℕ → X Ω}

def Limits (ν R : ℝ) (y : X Ω) (z : ℕ → X Ω) : Prop :=
  ∀ v : X Ω,
    Tendsto (fun n => ‖z n - v‖^2) atTop (𝓝 (‖y-v‖^2 + R^2/(2*ν))) ∧
    Tendsto (fun n => ‖curl Ω (z n - v)‖^2) atTop
      (𝓝 (‖curl Ω (y-v)‖^2 + R^2/(2*ν)))

theorem norm_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w d : ℕ → E} {u : E} {a : ℕ → ℝ} {A : ℝ}
    (hw : Tendsto (fun n => ‖w n‖^2) atTop (𝓝 1))
    (hp : Tendsto (fun n => ⟪u,w n⟫_ℝ) atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 A)) (hd : Tendsto (fun n => d n - u - a n • w n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖d n‖^2) atTop (𝓝 (‖u‖^2 + A^2)) := by
  have h₀ : Tendsto (fun n => ‖u + a n • w n‖^2) atTop (𝓝 (‖u‖^2 + A^2)) := by
    simp only [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    simpa only [mul_zero,add_zero,mul_one] using
      ((tendsto_const_nhds (x := ‖u‖^2)).add ((ha.mul hp).const_mul 2)).add ((ha.pow 2).mul hw)
  have h₁ : Tendsto (fun n => ‖u + a n • w n‖) atTop (𝓝 (Real.sqrt (‖u‖^2 + A^2))) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h₀.sqrt
  have h₂ : Tendsto (fun n => ‖d n‖) atTop (𝓝 (Real.sqrt (‖u‖^2 + A^2))) := by
    refine h₁.congr_dist (squeeze_zero (fun _ => dist_nonneg) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp hd))
    intro n
    rw [dist_comm,sub_sub]
    exact dist_norm_norm_le _ _
  simpa only [Real.sq_sqrt (show 0 ≤ ‖u‖^2 + A^2 by positivity)] using h₂.pow 2

theorem Series.limits (L : Series Ω ν T) (dom : Domain Ω Γ) (hν : 0 < ν)
    (h : Tendsto (fun n => curl Ω (z n) - curl Ω y -
      (L.P n).amplitude R • curl Ω (L.P n).y) atTop (𝓝 0)) :
    Limits ν R y z := by
  let K := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have hk (u : X Ω) : K (curl Ω u) = u := reconstruction_curl dom.curl_bijective u
  have hK : Tendsto (fun n => z n - y - (L.P n).amplitude R • (L.P n).y) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_zero,map_sub,map_smul,hk]
      using (K.continuous.tendsto 0).comp h
  have he : R^2 / (2*ν) = (R / Real.sqrt (2*ν))^2 := by
    rw [div_pow,Real.sq_sqrt (by positivity)]
  intro v
  rw [he]
  constructor
  · have hp : Tendsto (fun n => ⟪y-v,(L.P n).y⟫_ℝ) atTop (𝓝 0) := by
      simpa only [ContinuousLinearMap.comp_apply,hk,map_zero,innerSL_apply_apply] using
        L.weak ((innerSL ℝ (y-v)).comp K)
    refine norm_limit L.size hp (L.amplitudes hν R) ?_
    simpa only [sub_sub_sub_cancel_right] using hK
  · have hp : Tendsto (fun n => ⟪curl Ω (y-v),curl Ω (L.P n).y⟫_ℝ) atTop (𝓝 0) := by
      simpa only [map_zero,innerSL_apply_apply] using L.weak (innerSL ℝ (curl Ω (y-v)))
    have hs : Tendsto (fun n => ‖curl Ω (L.P n).y‖^2) atTop (𝓝 1) := by
      simp only [Pulse.unit,one_pow]
      exact tendsto_const_nhds
    refine norm_limit hs hp (L.amplitudes hν R) ?_
    simpa only [map_sub,sub_sub_sub_cancel_right] using h

theorem Series.wall (L : Series Ω ν T) (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (R : ℝ) (ha : Planar.Interior.Pulse T α)
    (hy : Wall.Ends p φ ν T x F α y)
    (hz : ∀ n, Wall.Ends p φ ν T x (F+(L.P n).force R) α (z n)) :
    Limits ν R y z :=
  L.limits dom hν (L.remainder dom hν hT hf R ha hy hz)

theorem Series.interior (L : Series Ω ν T) (dom : Domain Ω Γ) (p : Densities c)
    (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ) (R : ℝ) (ha : Planar.Interior.Pulse T α)
    (W : H Ω) (hy : Interior.Solves Ω ν T x (Planar.Interior.load F W α) y)
    (hz : ∀ n, Interior.Solves Ω ν T x (Planar.Interior.load (F+(L.P n).force R) W α) (z n)) :
    Limits ν R y z := by
  have ha₀ : Planar.Interior.Pulse T 0 := ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
  refine L.wall dom hν hT (Planar.Interior.load_mem ha hf W) R ha₀ (free_wall p p.u hy) ?_
  intro n
  have he : Planar.Interior.load F W α + (L.P n).force R =
      Planar.Interior.load (F+(L.P n).force R) W α := by
    funext t
    simp only [Planar.Interior.load,Pi.add_apply]
    abel
  rw [he]
  exact free_wall p p.u (hz n)

end SingleControl.ForceFloor
