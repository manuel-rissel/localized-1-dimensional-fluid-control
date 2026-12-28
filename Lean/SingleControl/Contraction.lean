module
public import SingleControl.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Error propagation by the finite-rank averaging step -/
@[expose] public noncomputable section
namespace SingleControl.Ages
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} {A : ℝ} {w h P : Fin (n+1) → X → ℝ} {f g : X → ℝ}

/-- A finite sum gives integrability before any interchange of integrals. -/
theorem row_integrable (hf : ∀ i, Integrable (fun y => h i y * f y) μ) (x : X) :
    Integrable (fun y => kernel A w h x y * f y) μ := by
  simp only [kernel,mul_assoc,Finset.sum_mul]
  exact (integrable_finsetSum _ fun i _ => (hf i).const_mul (w i x)).const_mul _

theorem row (hh : Centered μ A h) (x : X) : Integrable (kernel A w h x) μ :=
  (integrable_finsetSum _ fun i _ => (hh.integrable i).const_mul (w i x)).const_mul _

theorem mean_preserved (hw : Centered μ A w) (hh : Centered μ A h)
    (hf : ∀ i, Integrable (fun y => h i y * f y) μ) :
    Integrable (average μ A w h f) μ ∧ (∫ x, average μ A w h f x ∂μ) = ∫ x, f x ∂μ := by
  let b i := ∫ y, h i y * f y ∂μ
  have he : average μ A w h f = fun x => A⁻¹ * ∑ i, w i x * b i :=
    funext (average_eq hf)
  rw [he]
  refine ⟨(integrable_finsetSum _ fun i _ => (hw.integrable i).mul_const _).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hw.integrable i).mul_const _)]
  simp [integral_mul_const,hw.mean,b,hh.unit,hw.positive.ne']

theorem square_le (hw : Centered μ A w) (hh : Centered μ A h)
    (hk : ∀ x y, 0 ≤ kernel A w h x y)
    (hf : ∀ i, Integrable (fun y => h i y * f y) μ)
    (hf₂ : ∀ i, Integrable (fun y => h i y * f y ^ 2) μ) (x : X) :
    average μ A w h f x ^ 2 ≤ average μ A w h (fun y => f y ^ 2) x := by
  let a := average μ A w h f x
  have hi₁ := (row_integrable (A := A) (w := w) hf x).const_mul (2*a)
  have hi₂ := (row (A := A) (w := w) hh x).const_mul (a^2)
  have hi := hi₁.sub hi₂
  have hm := integral_mono hi (row_integrable (A := A) (w := w) (f := fun y => f y ^ 2) hf₂ x)
    (by
      intro y
      simp only [Pi.sub_apply]
      nlinarith [mul_nonneg (hk x y) (sq_nonneg (f y - a))])
  rw [integral_sub' hi₁ hi₂,integral_const_mul,integral_const_mul,marginal hw hh] at hm
  change 2*a * a - a^2 * 1 ≤ average μ A w h (fun y => f y ^ 2) x at hm
  change a^2 ≤ _
  linarith

theorem contraction (hw : Centered μ A w) (hh : Centered μ A h)
    (hk : ∀ x y, 0 ≤ kernel A w h x y)
    (hf : ∀ i, Integrable (fun y => h i y * f y) μ)
    (hf₂ : ∀ i, Integrable (fun y => h i y * f y ^ 2) μ) :
    Integrable (fun x => average μ A w h f x ^ 2) μ ∧
    (∫ x, average μ A w h f x ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ := by
  obtain ⟨hi,he⟩ := mean_preserved hw hh (f := fun y => f y ^ 2) hf₂
  have hb := square_le hw hh hk hf hf₂
  have hi' : Integrable (fun x => average μ A w h f x ^ 2) μ := by
    have ha := (mean_preserved hw hh hf).1.aestronglyMeasurable
    refine hi.mono' (by simp only [sq]; exact ha.mul ha) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb x
  exact ⟨hi',(integral_mono hi' hi hb).trans_eq he⟩

/-- The L² error in the incident vorticity is an upper bound for the
L² error of the averaged target. -/
theorem packet_error (hw : Centered μ A w) (hh : Centered μ A h)
    (hk : ∀ x y, 0 ≤ kernel A w h x y)
    (hi : ∀ i j, Integrable (fun y => h i y * P j y) μ)
    (hinv : (pairing μ h P).det ≠ 0) (b : Fin (n+1) → ℝ)
    {Z : X → ℝ} (hz : ∀ i, Integrable (fun y => h i y * Z y) μ)
    (hz₂ : ∀ i, Integrable (fun y => h i y * Z y ^ 2) μ) :
    let c := coefficients (pairing μ h P) (A • b)
    (∫ x, (average μ A w h (combine P c + Z) x - combine w b x)^2 ∂μ) ≤
      ∫ x, Z x ^ 2 ∂μ := by
  intro c
  have he (x : X) :
      average μ A w h (combine P c + Z) x - combine w b x = average μ A w h Z x := by
    have ha := row_integrable (A := A) (w := w) (fun i => (pair_combine hi c i).1) x
    have hb := row_integrable (A := A) (w := w) hz x
    have hr : average μ A w h (combine P c) x = combine w b x :=
      congrFun (recover hw.positive hi hinv b) x
    simp only [average,Pi.add_apply,mul_add] at hr ⊢
    rw [integral_add ha hb,hr,add_sub_cancel_left]
  simp_rw [he]
  exact (contraction hw hh hk hz hz₂).2

end SingleControl.Ages
