module
public import SingleControl.OrbitDifferenceTorusReturn
import Mathlib.Tactic.Abel

/-! # The difference source on a periodic Euler trajectory -/

@[expose] public noncomputable section
namespace SingleControl.OrbitDifference
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.RotationEquations (mixed mixed_add mixed_sub)
open ControlFoundations.ScalarForcing (mixed_flip mixed_expand mixed_scale)
open ControlFoundations.AdjointMean (average)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {A : Submodule ℝ H1} {u v D F : SmoothField} {Y Z W U : ℝ → SmoothField}
variable {s S t a b : ℝ}

theorem polarization (u v : SmoothField) :
    mixed 1 u v = realize 1 (B u) + realize 1 (B v) - realize 1 (B (u-v)) := by
  have he := Planar.TorusCriterion.diagonal 1 (u-v)
  have hm (x y z : SmoothField) : mixed 1 (x-y) z = mixed 1 x z - mixed 1 y z := by
    rw [mixed_flip,mixed_sub,mixed_flip 1 z x,mixed_flip 1 z y]
  rw [hm,mixed_sub,mixed_sub,Planar.TorusCriterion.diagonal,Planar.TorusCriterion.diagonal,mixed_flip 1 v u] at he
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp (show (2:ℝ) •
      (mixed 1 u v - (realize 1 (B u) + realize 1 (B v) - realize 1 (B (u-v)))) = 0 from
    ?_)).resolve_left two_ne_zero
  rw [← sub_self ((2:ℝ) • realize 1 (B (u-v)))]
  conv_rhs => rhs; rw [← he]
  simp only [two_smul]
  abel

def difference_source (F : SmoothField) (Y : ℝ → SmoothField) (s t : ℝ) : SmoothField :=
  (2:ℝ) • F - B (Y (t-s)-Y t)

theorem difference_derivative (hy : Entire F Y) (s t : ℝ) :
    HasDerivAt (fun x => realize 1 (variation F Y s x))
      (realize 1 (difference_source F Y s t) - mixed 1 (Y t) (variation F Y s t)) t := by
  have h := (hy.deriv 1 (t-s)).scomp t ((hasDerivAt_id' t).sub_const s)
  have he := h.fun_add (((hasDerivAt_id' t).sub_const s).fun_smul (hy.tangent_deriv 1 t))
  simp only [Function.comp_def,one_smul,smul_neg,map_sub,tangent] at he
  simp only [variation,difference_source,map_add,map_smul,mixed_add,mixed_scale,
    mixed_flip 1 (Y t) (Y (t-s)),polarization (Y (t-s)) (Y t),two_smul,tangent,map_sub]
  convert he using 1
  abel

theorem difference_mean (hy : Entire F Y) (s t : ℝ) :
    physicalMean (difference_source F Y s t) = 0 := by
  have hb := B_mean (solenoidalFields.sub_mem (hy.sol (t-s)) (hy.sol t))
  change average (difference_source F Y s t) = 0
  rw [difference_source,map_sub,map_smul,show average F = 0 from hy.zero,smul_zero,
    show average _ = 0 from hb,sub_zero]

def Shift (A : Submodule ℝ H1) (Y : ℝ → SmoothField) (s : ℝ) : Prop :=
  ∀ t : ℝ, realize 1 (B (Y (t-s)-Y t)) ∈ A

theorem torus_variation (hy : Entire F Y) (hc : IsClosed (A : Set H1))
    (hp : PreservesFrom A Y S) (hs : s ∈ Icc (0:ℝ) S) (he : Shift A Y s)
    (h₀ : realize 1 (Y 0) ∈ A) (hf : realize 1 F ∈ A) :
    realize 1 (Y (S-s)) + (S-s) • realize 1 (tangent F (Y S)) ∈ A := by
  have hz (t : ℝ) (_ : t ∈ Icc s S) : variation F Y s t ∈ solenoidalFields :=
    solenoidalFields.add_mem (hy.sol _) (solenoidalFields.smul_mem _ (hy.tangent_sol _))
  have hm (t : ℝ) : realize 1 (difference_source F Y s t) ∈ A := by
    rw [difference_source,map_sub,map_smul]
    exact A.sub_mem (A.smul_mem _ hf) (he t)
  have h := torus_return (hy.driven S) hs hc hp hz
    (fun t _ => ⟨difference_source F Y s t,
      solenoidalFields.sub_mem (solenoidalFields.smul_mem _ hy.force) (B_sol _),
      difference_mean hy s t,hm t,difference_derivative hy s t⟩)
    (by rw [variation_initial];exact hy.mean 0) (by rwa [variation_initial])
  rwa [variation,map_add,map_smul] at h

end SingleControl.OrbitDifference
