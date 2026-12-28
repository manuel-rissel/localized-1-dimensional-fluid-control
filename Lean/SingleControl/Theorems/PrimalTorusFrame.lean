module
public import SingleControl.PeriodicExtraArrangement
public import Planar.Overlap.Seed
import Mathlib.Tactic.Ring

/-! # The circular seed in either orientation of a flat chart -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalTorus
open Set FlowAnalysis SingleControl.PeriodicExtra Planar.Dependency
open Planar.Overlap (vortex)
open scoped ComplexConjugate
local notation "P" => ℝ × ℝ
local notation "χ" => Complex.equivRealProdCLM
local notation "Frame" => ℂ ≃ₗᵢ[ℝ] ℂ

private def quarter (x : P) : P := (-x.2,x.1)

private theorem rotate_quarter (a : Circle) (x : P) :
    axes (rotation a) (quarter x) = quarter (axes (rotation a) x) := by
  simp [quarter,axes_apply,Complex.equivRealProdCLM_apply,
    Complex.equivRealProdCLM_symm_apply,rotation_apply]
  constructor <;> ring

private theorem orientation (e : Frame) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ x, axes e (quarter x) = d • quarter (axes e x) := by
  obtain ⟨a,rfl|rfl⟩ := linear_isometry_complex e
  · exact ⟨1,one_ne_zero,fun x => by rw [one_smul,rotate_quarter]⟩
  refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun x => ?_⟩
  have ht (y : P) : axes (Complex.conjLIE.trans (rotation a)) y =
      axes (rotation a) (axes Complex.conjLIE y) := by
    rw [axes_apply (rotation a),axes_code]; rfl
  have hm : axes Complex.conjLIE (quarter x) = -quarter (axes Complex.conjLIE x) := by
    rw [mirror,mirror]
    simp [quarter]
  rw [ht,ht,hm,map_neg,rotate_quarter,neg_one_smul]

private theorem small (s : ℝ) (x : P) :
    Cutoff.smallW s x = Cutoff.seedCoefficient s (x.1^2+x.2^2) • quarter x := by
  simp [Cutoff.smallW,quarter,neg_mul]

private theorem axes_sq (e : Frame) (x : P) :
    (axes e x).1 ^ 2 + (axes e x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  have h := congrArg (fun t : ℝ => t^2) (axes_radius e x)
  simpa only [ControlFoundations.ActuatorFormula.radius,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] using h

theorem seed_in_frame (e : Frame) (z : P) (a : ℝ) :
    ∃ d : ℝ, d ≠ 0 ∧ moveChart z (push e (seed a)) =
      d • vortex (a/1000) (z+χ (e (Planar.Centres.p a))) := by
  obtain ⟨d,hd,he⟩ := orientation e
  refine ⟨d,hd,?_⟩
  funext y
  obtain ⟨x,hx⟩ := (axes e).surjective (y-z)
  change push e (seed a) (y-z) = d • Cutoff.smallW (a/1000) (y-(z+χ (e (Planar.Centres.p a))))
  rw [sub_add_eq_sub_sub,← hx,push_at,← axes_center,← map_sub]
  change axes e (Cutoff.smallW (a/1000) (x-χ (Planar.Centres.p a))) = _
  rw [small,small,axes_sq,map_smul,he,smul_comm]

end SingleControl.Theorems.PrimalTorus
