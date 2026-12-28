module
public import SingleControl.SignedGridJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Products and rescaled translates of wall windows -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

variable {L h u τ l Q s θ t v r M R d T O gain : ℝ} {K K₀ U I : Set ℝ}
    {k n : ℤ} {b φ χ ψ : ℝ → ℝ} {f : Frame L}
    {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
    {dom : Domain Ω Γ} {F : Finset (Probe I)} {i j : Inlet.Fibre p t}
    {e : Persistent dom B F U} {q : Window B U u} {a : Aligned f c θ}
    {prep : Calibration.Preparation b}


theorem grid_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem grid_add {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a+b| ≤ A+B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

theorem Jet.mul (hf : Jet φ h M) (hg : Jet ψ h R) (hh : 0 < h) :
    Jet (fun x => φ x * ψ x) h (4*M*R) := by
  have hm := hf.nn
  have hr := hg.nn
  have hd : deriv (fun x => φ x * ψ x) =
      fun x => deriv φ x * ψ x + φ x * deriv ψ x :=
    funext fun x => ((dh hf.smooth x).mul (dh hg.smooth x)).deriv
  refine ⟨hf.smooth.mul hg.smooth,fun x =>
    (grid_mul (hf.bound x) (hg.bound x)).trans (by nlinarith),?_,?_⟩
  · intro x
    rw [hd]
    refine (grid_add (grid_mul (hf.first x) (hg.bound x))
      (grid_mul (hf.bound x) (hg.first x))).trans ?_
    field_simp
    nlinarith
  intro x
  have he := ((dh (smooth_deriv hf.smooth) x).mul (dh hg.smooth x)).add
    ((dh hf.smooth x).mul (dh (smooth_deriv hg.smooth) x))
  erw [hd,he.deriv]
  refine (grid_add (grid_add (grid_mul (hf.second x) (hg.bound x))
    (grid_mul (hf.first x) (hg.first x))) (grid_add (grid_mul (hf.first x) (hg.first x))
    (grid_mul (hf.bound x) (hg.second x)))).trans_eq ?_
  field_simp
  ring

def tileWindow (χ : ℝ → ℝ) (h u v : ℝ) := χ ((v-u)/h)

theorem Jet.window (hf : Jet φ 1 M) (hg : Jet χ 1 R) (hh : 0 < h) (hs : h ≤ 1)
    (u : ℝ) : Jet (tileWindow χ h u ∘ φ) h (R*(M*M+M+1)) := by
  have hm := hf.nn
  have hr := hg.nn
  let g := fun x => (φ x-u)/h
  have hd (x : ℝ) : HasDerivAt g (deriv φ x / h) x :=
    ((dh hf.smooth x).sub_const u).div_const h
  have he : deriv (tileWindow χ h u ∘ φ) =
      fun x => deriv χ (g x) * (deriv φ x / h) :=
    funext fun x => ((dh hg.smooth (g x)).comp x (hd x)).deriv
  have hx (x : ℝ) : |deriv χ x| ≤ R := by simpa using hg.first x
  have hy (x : ℝ) : |deriv (deriv χ) x| ≤ R := by simpa using hg.second x
  have hz (x : ℝ) : |deriv φ x / h| ≤ M / h := by
    rw [abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right (by simpa using hf.first x) hh.le
  have hz' (x : ℝ) : |deriv (deriv φ) x / h| ≤ M / h := by
    rw [abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right (by simpa using hf.second x) hh.le
  refine ⟨hg.smooth.comp ((hf.smooth.sub contDiff_const).div_const _),
    fun x => (hg.bound (g x)).trans (le_mul_of_one_le_right hr (by nlinarith)),?_,?_⟩
  · intro x
    rw [he]
    refine (grid_mul (hx _) (hz _)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hr) hh.le
  intro x
  have hd' := ((dh (smooth_deriv hg.smooth) (g x)).comp x (hd x)).mul
    ((dh (smooth_deriv hf.smooth) x).div_const h)
  erw [he,hd'.deriv]
  refine (grid_add (grid_mul (grid_mul (hy _) (hz _)) (hz _))
    (grid_mul (hx _) (hz' _))).trans ?_
  field_simp
  nlinarith [mul_le_of_le_one_right (mul_nonneg hm hr) hs]

end SingleControl.Signed
