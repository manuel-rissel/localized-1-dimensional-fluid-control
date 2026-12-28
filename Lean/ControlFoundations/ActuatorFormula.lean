module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicData
public import ControlFoundations.RadialCutoffs

/-!
# The summands A and F of the actuator in physical coordinates

Lengths in A, M, H and F below are measured on the chart of period 2π.
The hypotheses on the chart are imposed when the fields are periodized.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.ActuatorFormula
open FlowAnalysis Registry RadialCutoffs

def radius (x : Plane) := Real.sqrt (x.1^2 + x.2^2)
def spin (k : ℝ) (x : Plane) : Plane := (-k * x.2, k * x.1)
def A (a : ℝ) (x : Plane) := spin (χ (2*a) (5*a/2) (radius x)) x
def M (a : ℝ) (z x : Plane) := spin (χ (a/20) (a/10) (radius (x-z))) (x-z)
def H (a : ℝ) (z x : Plane) :=
  spin (Cutoff.theta (1 - radius (x-z)^2 / (a/1000)^2)) (x-z)
def c (a : ℝ) : Plane := (a,0)
def d (a : ℝ) : Plane := (a/2,a * Real.sqrt 3/2)
def F (a : ℝ) (x : Plane) := M a (c a) x + H a (d a) x
def formula (a : ℝ) : Fin 2 → Plane → Plane := ![A a,F a]

theorem spin_scale (k : ℝ) (x : Plane) :
    period • spin k x = spin k (period • x) := by
  ext <;> simp only [spin,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem radius_scale (x : Plane) :
    radius (period • x) = period * radius x := by
  simp only [radius,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq period_pos.le]

theorem outer (a : ℝ) (x : Plane) :
    period • largeV true (a/2) 0 0 x = A (period*a) (period • x) := by
  unfold A
  rw [radius_scale,← spin_scale]
  simp only [largeV,sub_zero,outer_formula,period,radius,spin]

theorem medium (a : ℝ) (z x : Plane) :
    period • largeV false (a/50) z.1 z.2 x =
      M (period*a) (period • z) (period • x) := by
  unfold M
  rw [← smul_sub,radius_scale,← spin_scale]
  simp only [largeV,medium_formula,period,radius,spin,Prod.fst_sub,Prod.snd_sub]

theorem seed {a : ℝ} (ha : 0 < a) (z x : Plane) :
    period • Cutoff.smallW (a/1000) (x-z) =
      H (period*a) (period • z) (period • x) := by
  unfold H
  rw [← smul_sub,radius_scale,← spin_scale,mul_pow,show (period*a/1000)^2 =
    period^2*(a/1000)^2 by ring,mul_div_mul_left _ _ (pow_ne_zero 2 period_pos.ne')]
  simp only [radius,Real.sq_sqrt (by positivity : 0 ≤ (x-z).1^2 + (x-z).2^2),spin,
    Cutoff.smallW,Cutoff.seedCoefficient_formula (by positivity : 0 < a/1000)]

theorem scale_c (a : ℝ) : period • c a = c (period*a) := by
  simp [c,Prod.smul_mk]

theorem scale_d (a : ℝ) : period • d a = d (period*a) := by
  ext <;> simp only [d,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

end ControlFoundations.ActuatorFormula
