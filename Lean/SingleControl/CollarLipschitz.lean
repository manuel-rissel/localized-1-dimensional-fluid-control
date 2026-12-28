module

public import SingleControl.CollarWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform model Lipschitz estimates on the full half-plane
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

open scoped NNReal
namespace Basis

def osc (n : ℝ) (a : Bool) (x : ℝ) : Plane :=
  (|n| * trig n a x,deriv (trig n a) x)

def damp (n D : ℝ) := exp (-|n| * D)

def modeField (n : ℝ) (a : Bool) (y : Plane) : Plane := damp n y.2 • osc n a y.1

theorem osc_le (n : ℝ) (a : Bool) (x : ℝ) : ‖osc n a x‖ ≤ |n| := by
  simp only [osc,Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_abs]
  exact max_le (mul_le_of_le_one_right (abs_nonneg _) (trig_bound _ _ _))
    (trig_deriv_bound _ _ _)

theorem osc_lip (n : ℝ) (a : Bool) (x y : ℝ) :
    dist (osc n a x) (osc n a y) ≤ n^2 * dist x y := by
  have hs (u : ℝ) : HasDerivAt (osc n a)
      (|n| * deriv (trig n a) u,-n^2 * trig n a u) u := by
    rw [← trig_second]
    exact ((dh (trig_smooth n a) u).const_mul _).prodMk
      (dh (smooth_deriv (trig_smooth n a)) u)
  have hL : LipschitzOnWith ⟨n^2,sq_nonneg _⟩ (osc n a) univ := by
    refine convex_univ.lipschitzOnWith_of_nnnorm_deriv_le
      (fun u _ => (hs u).differentiableAt) ?_
    intro u _
    change ‖deriv (osc n a) u‖ ≤ n^2
    rw [(hs u).deriv]
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_abs,abs_neg,abs_of_nonneg (sq_nonneg n)]
    refine max_le ?_ (mul_le_of_le_one_right (sq_nonneg _) (trig_bound _ _ _))
    exact (mul_le_mul_of_nonneg_left (trig_deriv_bound _ _ _) (abs_nonneg _)).trans_eq
      (by rw [← sq,sq_abs])
  exact hL.dist_le_mul x (mem_univ _) y (mem_univ _)

theorem damp_le (n : ℝ) {D : ℝ} (hD : 0 ≤ D) : ‖damp n D‖ ≤ 1 := by
  rw [damp,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff,neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (abs_nonneg _) hD)

theorem damp_lip (n : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (damp n x) (damp n y) ≤ |n| * dist x y := by
  have hs (u : ℝ) : HasDerivAt (damp n) (damp n u * -|n|) u := by
    exact (show HasDerivAt (fun D => exp (-|n| * D)) (exp (-|n| * u) * -|n|) u from by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (-|n|)).exp)
  have hL : LipschitzOnWith ⟨|n|,abs_nonneg _⟩ (damp n) (Ici 0) := by
    refine (convex_Ici _).lipschitzOnWith_of_nnnorm_deriv_le
      (fun u _ => (hs u).differentiableAt) ?_
    intro u hu
    change ‖deriv (damp n) u‖ ≤ |n|
    rw [(hs u).deriv,norm_mul,norm_neg,Real.norm_eq_abs |n|,abs_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (damp_le n hu)
  exact hL.dist_le_mul x hx y hy

theorem mode_le (n : ℝ) (a : Bool) {x : Plane} (hx : 0 ≤ x.2) :
    ‖modeField n a x‖ ≤ |n| := by
  rw [modeField,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (damp_le n hx)).trans (osc_le _ _ _)

theorem mode_lip (n : ℝ) (a : Bool) {x y : Plane} (hx : 0 ≤ x.2) (hy : 0 ≤ y.2) :
    dist (modeField n a x) (modeField n a y) ≤ (n^2+n^2)*dist x y := by
  have h₁ : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq];exact le_max_left _ _
  have h₂ : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq];exact le_max_right _ _
  rw [add_mul,modeField,modeField]
  refine (dist_triangle _ (damp n x.2 • osc n a y.1) _).trans (add_le_add ?_ ?_)
  · exact (dist_smul_le _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (damp_le n hx)).trans
      ((osc_lip _ _ _ _).trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))))
  rw [dist_eq_norm,← sub_smul,norm_smul,← dist_eq_norm]
  refine (mul_le_mul (damp_lip n hx hy) (osc_le _ _ _) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_right_comm,← sq,sq_abs]
  exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

def gain (l : Leg U) (b : Plane) : ℝ := l.time * (l.a b.2 * b.1)

theorem formula (l : Leg U) (b y : Plane) :
    l.velocity b y = gain l b • modeField l.n l.sine y := by
  obtain ⟨x,d⟩ := y
  rw [Leg.velocity,field_formula,smul_smul]
  simp only [gain,modeField,damp,osc,Prod.smul_mk,smul_eq_mul]
  congr 1
  ring

end Basis
end SingleControl.CollarWave
