module
public import SingleControl.Theorems.JointLimitSum

/-! # Vanishing drift perturbations with convergent total loads -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace


open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}
variable {a b t μ : ℝ} {w : Cone.Rough.V (interior A) T} {M N : Scalar (interior A) →L[ℝ] H (interior A)}
variable {I : ℕ → Type} [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot}
  {Δ h : ℕ → ℝ} {F : ℕ → Load (interior A) T} {D' : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {L δ : ℝ} {E : Set Plane} {f : Frame L} {V : Plane → Plane}
  {e : ℕ → Wall L} {r : ℕ → Lp ℝ 2 (time T)}
  {M' N' : ℕ → Scalar (interior A) →L[ℝ] H (interior A)} {μ' : ℕ → ℝ}
  {G' : ℕ → Load (interior A) T} {D₀ : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {x : H (interior A)} {x' : ℕ → H (interior A)} {u : ℕ → Cone.Rough.V (interior A) T} {U : ℕ → ℝ → H (interior A)} {W : ℝ → H (interior A)}
  {d : ℕ → Lp ℝ 2 (time T)}

theorem slot_angle_terminal (dom : Domain (interior A) Γ) {s : ℝ} (hs : 0 < s) (hT : s < T)
    (hx : Tendsto x' atTop (𝓝 x)) (hF : Tendsto F atTop (𝓝 G))
    (hd : ∀ n, DriftDistance (D₀ n) B (d n)) (hd₀ : Tendsto d atTop (𝓝 0))
    (hb : ∀ n, Bounded (D₀ n) C)
    (hw : ∀ n, Transported (D' n) (window a b (μ' n) (M' n) (N' n)))
    (hm : Tendsto (fun n => ‖M' n + μ' n • N' n‖) atTop (𝓝 0))
    (hu : ∀ n, Path l 1 (x' n) (u n)
      (F n + (D₀ n + D' n) (u n)) (U n))
    (hz : Path l 1 x w (G+B w) W)
    {j : Lp (H (interior A)) 2 (time T)} {j' : ℕ → Lp (H (interior A)) 2 (time T)}
    (hf : Tendsto j' atTop (𝓝 j))
    (hi : ∀ n, FinalBalance l s (j' n) (u n) (U n))
    (hf₀ : FinalBalance l s j w W) :
    Tendsto (fun n => curl (interior A) (strongValue (interior A) (U n T))) atTop
      (𝓝 (curl (interior A) (strongValue (interior A) (W T)))) := by
  have h₁ := (hm.const_mul ‖curl (interior A)‖).const_add C
  rw [mul_zero,add_zero] at h₁
  exact stable_terminal dom hs hT hx hF
    (fun n => gap_sum (drift_gap (window_bound (hw n)) (norm_nonneg _) (D₀ n)) (hd n))
    (gaps_zero (const_zero hm) hd₀) h₁ (fun n => drift_add (window_bound (hw n)) (hb n))
    hu hz hf hi hf₀

end SingleControl.Calibration
