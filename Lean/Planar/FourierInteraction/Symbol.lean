module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Modes
public import FlowAnalysis.FourierLeray

/-!
# The transverse and longitudinal parts of the two-mode interaction

The real decomposition is shared by the complex coefficient calculation and the
real Helmholtz calculation. The coefficient operator here is the orthogonal
projection used by the full-mean torus Leray operator.
-/

@[expose] public section
noncomputable section
namespace Planar.FourierInteraction

open Planar.Fourier FlowAnalysis
open FlowAnalysis.FourierLeray (Frequency Coefficient frequencyVector)

abbrev Plane := ℝ × ℝ

def coords (k : Freq) : Plane := (k.1, k.2)

def tangent (k : Freq) : Plane := coords (turn k)

def frequency (k : Freq) : Frequency := ![k.1, k.2]

def amplitude (k : Freq) : Coefficient := frequencyVector (frequency (turn k))

def longitudinal (k l : Freq) : ℝ :=
  (wedge k l : ℝ) * (ip (turn (l - k)) (k + l) : ℝ) / (lenSq (k + l) : ℝ)

theorem opposite {k l : Freq} (h : k + l = 0) : wedge k l = 0 := by
  have hl : l = -k := by
    calc
      l = -k + (k + l) := by abel
      _ = -k := by rw [h, add_zero]
  simp [hl, wedge]
  ring

private theorem len_nonzero {m : Freq} (hm : m ≠ 0) : (lenSq m : ℝ) ≠ 0 := by
  have hn : frequency m ≠ 0 := by
    intro h
    exact hm (Prod.ext (congrFun h 0) (congrFun h 1))
  have hp := FourierLeray.squaredFrequency_pos _ hn
  rw [FourierLeray.squaredFrequency_coordinates] at hp
  simpa [lenSq, frequency] using hp.ne'

private theorem decompose_aux (a : ℝ) (d m : Freq) (hm : m ≠ 0) :
    a • tangent d =
      (a * (ip (turn d) (turn m) : ℝ) / (lenSq m : ℝ)) • tangent m +
      (a * (ip (turn d) m : ℝ) / (lenSq m : ℝ)) • coords m := by
  have h := len_nonzero hm
  simp [lenSq] at h
  apply Prod.ext <;> simp [tangent, coords, ip, turn, lenSq] <;> field_simp <;> ring

/-- The formula before projecting also holds at zero. In that case the
coefficient already vanishes, independently of the choice of projection. -/
theorem decompose (k l : Freq) :
    (wedge k l : ℝ) • tangent (l - k) =
      multiplier k l • tangent (k + l) + longitudinal k l • coords (k + l) := by
  by_cases h : k + l = 0
  · simp [multiplier, longitudinal, opposite h]
  exact decompose_aux _ _ _ h

theorem transverse (m : Freq) :
    FourierLeray.multiplier (frequency m) (amplitude m) = amplitude m := by
  apply (FourierLeray.multiplier_eq_self_iff _ _).mpr
  simp [FourierLeray.frequencyDivergence, Fin.sum_univ_two, amplitude, frequency, turn]
  ring

private def complexify : Plane →ₗ[ℝ] Coefficient where
  toFun p := WithLp.toLp 2 ![(p.1 : ℂ), (p.2 : ℂ)]
  map_add' u v := by ext i : 1; fin_cases i <;> simp
  map_smul' c u := by ext i : 1; fin_cases i <;> simp [Complex.real_smul]

private theorem complexify_coords (m : Freq) :
    complexify (coords m) = frequencyVector (frequency m) := by
  ext i : 1
  fin_cases i <;> simp [complexify, coords, frequency, frequencyVector]

private theorem complexify_tangent (m : Freq) :
    complexify (tangent m) = amplitude m := complexify_coords _

/-- Project the coefficient along the actual divergence-free line. -/
theorem projected_amplitude (k l : Freq) :
    FourierLeray.multiplier (frequency (k + l)) ((wedge k l : ℂ) • amplitude (l - k)) =
      (multiplier k l : ℂ) • amplitude (k + l) := by
  have hcast (r : ℝ) (v : Coefficient) : r • v = (r : ℂ) • v :=
    (IsScalarTower.algebraMap_smul ℂ r v).symm
  have hd := congrArg complexify (decompose k l)
  simp only [map_smul, map_add, complexify_tangent, complexify_coords,
    hcast, Complex.ofReal_intCast] at hd
  rw [hd, map_add, map_smul, map_smul, transverse, FourierLeray.multiplier_frequencyVector,
    smul_zero, add_zero]

theorem zero_projection (v : Coefficient) :
    FourierLeray.multiplier (frequency 0) v = v := by
  have h : frequency 0 = 0 := by ext i; fin_cases i <;> rfl
  rw [h, FourierLeray.multiplier_zero_frequency]

end Planar.FourierInteraction
