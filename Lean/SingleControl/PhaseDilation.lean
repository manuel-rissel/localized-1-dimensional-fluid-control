module
public import SingleControl.OrbitDifference
public import SingleControl.EnergyForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Differencing the Euler orbit under time dilations about an arbitrary phase -/

@[expose] public noncomputable section
namespace SingleControl.Phases
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution
open SingleControl.OrbitDifference
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {Y P : Motion Ω} {s t c h a S ε : ℝ}
  {E : Submodule ℝ (X Ω)}

def time (c h t : ℝ) := t + h*(t-c)

theorem time_mem (hc : c ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (hh : h ∈ Icc (-1:ℝ) 0) :
    time c h t ∈ Icc 0 S := by
  have he : time c h t = (1+h)*t+(-h)*c := by unfold time; ring
  have hu : 0 ≤ 1+h := by linarith [hh.1]
  rw [he]
  exact ⟨add_nonneg (mul_nonneg hu ht.1) (mul_nonneg (neg_nonneg.mpr hh.2) hc.1),
    by linarith [mul_le_mul_of_nonneg_left ht.2 hu,
      mul_le_mul_of_nonneg_left hc.2 (neg_nonneg.mpr hh.2)]⟩

theorem time_deriv (c h t : ℝ) : HasDerivAt (time c h) (1+h) t := by
  have H := (hasDerivAt_id' t).add (((hasDerivAt_id' t).sub_const c).const_mul h)
  rw [mul_one] at H
  exact H

def difference (Y : Motion Ω) (c h t : ℝ) := (1+h) • Y.q (time c h t) - Y.q t

def family (Y : Motion Ω) (c h : ℝ) : Motion Ω where
  q t := h⁻¹ • difference Y c h t
  r t := h⁻¹ • ((1+h) • ((1+h) • Y.r (time c h t)) - Y.r t)
  cont := by
    have ht : Continuous (time c h) := continuous_iff_continuousAt.mpr
      fun t => (time_deriv c h t).continuousAt
    exact (continuous_const (y := h⁻¹)).smul
      (((continuous_const (y := 1+h)).smul (Y.cont.comp ht)).sub Y.cont)
  slope := by
    have ht : Continuous (time c h) := continuous_iff_continuousAt.mpr
      fun t => (time_deriv c h t).continuousAt
    exact (continuous_const (y := h⁻¹)).smul (((continuous_const (y := 1+h)).smul
      ((continuous_const (y := 1+h)).smul (Y.slope.comp ht))).sub Y.slope)
  deriv t := by
    have hd := ((Y.deriv (time c h t)).scomp t (time_deriv c h t)).const_smul (1+h)
    exact (hd.sub (Y.deriv t)).const_smul h⁻¹

/-- Continuous at step zero, with value the desired first variation. -/
def quotient (Y : Motion Ω) (c h t : ℝ) :=
  (Y.q (time c h t)).1 + (t-c) • average Y (h*(t-c)) t

theorem average_mul (Y : Motion Ω) (t k : ℝ) :
    k • average Y k t = (Y.q (t+k)).1 - (Y.q t).1 := by
  by_cases hk : k = 0
  · simp [hk]
  rw [← average_eq Y hk,smul_inv_smul₀ hk]

theorem family_value (Y : Motion Ω) (c t : ℝ) (hh : h ≠ 0) :
    ((family Y c h).q t).1 = quotient Y c h t := by
  change h⁻¹ • ((1+h) • (Y.q (time c h t)).1 - (Y.q t).1) = _
  apply (inv_smul_eq_iff₀ hh).mpr
  rw [quotient,smul_add,smul_smul,average_mul,time,add_smul,one_smul]
  abel

theorem quotient_zero (Y : Motion Ω) (c t : ℝ) :
    quotient Y c 0 t = (Y.q t).1 + (t-c) • Y.r t := by
  simp only [quotient,time,zero_mul,add_zero,average_zero]

theorem quotient_continuous (Y : Motion Ω) (c : ℝ) :
    Continuous (Function.uncurry (quotient Y c)) := by
  have hk : Continuous (fun p : ℝ × ℝ => p.2-c) := continuous_snd.sub continuous_const
  have hm := continuous_fst.mul hk
  exact (Y.cont.fst.comp (continuous_snd.add hm)).add
    (hk.smul ((average_continuous Y).comp (hm.prodMk continuous_snd)))

end SingleControl.Phases
