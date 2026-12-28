module
public import SingleControl.InjectKernel
public import SingleControl.InjectTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Truncation before centering and the uniform bound on the inverse -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter Matrix SingleControl.Ages
open scoped Topology
set_option maxHeartbeats 300000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {n : ℕ} {w g h P : Fin (n+1) → X → ℝ} {A R B W M δ : ℝ}


theorem entry_stability {D : Mat (n+1)} (hD : D.det ≠ 0) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε > 0, ∀ T : Mat (n+1),
      (∀ i j, |T i j - D i j| ≤ ε) → T.det ≠ 0 ∧
      ∀ v, ‖coefficients T (A • v)‖ ≤ C*‖v‖ := by
  obtain ⟨C,hC,h⟩ := stable hD A
  let f : (Fin (n+1) → Fin (n+1) → ℝ) → Mat (n+1) := Matrix.of
  let d : Fin (n+1) → Fin (n+1) → ℝ := fun i j => D i j
  have hf : Tendsto f (𝓝 d) (𝓝 D) := tendsto_id
  obtain ⟨ε,he,hε⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hf.eventually h)
  refine ⟨C,hC,ε,he,?_⟩
  intro T ht
  let t : Fin (n+1) → Fin (n+1) → ℝ := fun i j => T i j
  have hb : t ∈ Metric.closedBall d ε := by
    rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg he.le]
    intro i
    rw [pi_norm_le_iff_of_nonneg he.le]
    intro j
    exact (Real.norm_eq_abs _).le.trans (ht i j)
  have h' := hε hb
  exact ⟨h'.1,fun v => (h'.2 v).2⟩

variable {D : Mat (n+1)} {p : ℝ → Fin (n+1) → X → ℝ} {y : ℝ → X → ℝ}

omit [IsFiniteMeasure μ] in
/-- Fix the cutoff radius first. The uniform bound on the inverse then
works for every sufficiently small physical thickness. -/
theorem choose_cutoff (hy : ∀ r, Measurable (y r)) (hB : 0 ≤ B)
    (hp : ∀ᶠ r : ℝ in 𝓝[>] 0, MomentBound μ B (y r) (p r))
    (hD : D.det ≠ 0)
    (ht : Tendsto (fun r => pairing μ (raw n (y r)) (p r)) (𝓝[>] 0) (𝓝 D)) (A : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      let T := pairing μ (trim n R (y r)) (p r)
      T.det ≠ 0 ∧ ∀ v, ‖coefficients T (A • v)‖ ≤ C * ‖v‖ := by
  obtain ⟨C,hC,ε,he,h⟩ := entry_stability hD A
  let R := 1 + B / (ε/2)
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hr := zero_lt_one.trans_le hR
  have hb : B/R^2 ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity : 0 < R^2)]
    have h₀ : B/(ε/2) ≤ R^2 := (le_add_of_nonneg_left zero_le_one).trans
      (show R ≤ R^2 by nlinarith only [hR])
    exact (div_le_iff₀ (half_pos he)).mp h₀ |>.trans_eq (mul_comm _ _)
  let T (r : ℝ) := pairing μ (raw n (y r)) (p r)
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, |T r i j-D i j| < ε/2 := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    have hj : Tendsto (fun r => T r i j) (𝓝[>] 0) (𝓝 (D i j)) :=
      ((continuous_id.matrix_elem i j).tendsto D).comp ht
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hj _ (half_pos he)
  refine ⟨R,hR,C,hC,?_⟩
  filter_upwards [hp,hh] with r hm hf
  apply h
  intro i j
  exact (abs_sub_le _ (T r i j) _).trans
    ((add_le_add ((truncation_error hR (hy r) hm i j).trans hb) (hf i j).le).trans_eq
      (add_halves ε))

theorem cutoff_selector (hw : Centered μ A w) (hw' : Tests w W) (hW : 0 ≤ W)
    (hy : ∀ r, Measurable (y r)) (hB : 0 ≤ B)
    (hp : ∀ᶠ r : ℝ in 𝓝[>] 0, MomentBound μ B (y r) (p r))
    (hD : D.det ≠ 0)
    (ht : Tendsto (fun r => pairing μ (raw n (y r)) (p r)) (𝓝[>] 0) (𝓝 D)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      Selector μ A M w (centeredRows μ A δ (trim n R (y r))) (p r) := by
  obtain ⟨R,hR,C,hC,hc⟩ := choose_cutoff hy hB hp hD ht A
  have hr := zero_lt_one.trans_le hR
  have hs : 0 ≤ (2*R)^(2*n) := by positivity
  obtain ⟨δ,hd,hd'⟩ := kernel_scale n hW hs
  refine ⟨R,hR,δ,hd,C * (1 + 1/δ + (2*R)^(2*n)),by positivity,?_⟩
  filter_upwards [hc,hp] with r h₁ h₂
  exact make_selector hw hw' (trim_tests n hR (hy r)) h₂.packet hs hd hd' h₁.1 hC h₁.2

end SingleControl.Injection
