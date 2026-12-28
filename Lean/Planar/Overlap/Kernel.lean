module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LensRotation
public import FlowAnalysis.PeriodicConvolution

/-!
# The shrinking lens argument, the physical mixed tensor and its normalization

Use the radial seed of (2.1) at radius s and a unit vector n in the
physical plane. The parameters are the half-separation t and the total
weight mₜ of the overlap. The kernel is minus the mixed tensor divided by
2t²mₜ as on p. 42. The estimates below use the exact radius √(s² − t²).
-/
@[expose] public noncomputable section
namespace Planar.Overlap
open Filter Set MeasureTheory FlowAnalysis
open FlowAnalysis.Cutoff FlowAnalysis.Periodization
open scoped Topology
set_option maxHeartbeats 1500000

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

def sq (p : Plane) : ℝ := p.1^2 + p.2^2

/-- The three independent entries of (Jp) ⊗ (Jp). -/
def projection (p : Plane) : Entry → ℝ
  | .nn => p.2^2
  | .ee => p.1^2
  | .ne => -(p.1 * p.2)

def weight (s : ℝ) (n : Plane) (t : ℝ) (p : Plane) : ℝ :=
  seedCoefficient s (sq (p - t • n)) * seedCoefficient s (sq (p + t • n))

def mass (s : ℝ) (n : Plane) (t : ℝ) : ℝ := ∫ p, weight s n t p

def density (s : ℝ) (n : Plane) (t : ℝ) (p : Plane) : ℝ :=
  weight s n t p / mass s n t

/-- The mixed stress Tₜ, centred at the midpoint of the two vortices. -/
def mixed (s : ℝ) (n : Plane) (t : ℝ) (j : Entry) (p : Plane) : ℝ :=
  LensRotation.mixedEntry j (smallW s (p - t • n)) (smallW s (p + t • n))

def kernel (s : ℝ) (n : Plane) (t : ℝ) (j : Entry) (p : Plane) : ℝ :=
  -mixed s n t j p / (2 * t^2 * mass s n t)

def radius (s t : ℝ) := Real.sqrt (s^2 - t^2)

variable {s t : ℝ} {n : Plane}

theorem mixed_formula (s : ℝ) (n : Plane) (t : ℝ) (j : Entry) (p : Plane) :
    mixed s n t j p = 2 * weight s n t p * (projection p j - t^2 * projection n j) := by
  cases j <;>
    simp only [mixed,weight,projection,LensRotation.mixedEntry,smallW,sq,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> ring

theorem weight_nonneg (s : ℝ) (n : Plane) (t : ℝ) (p : Plane) : 0 ≤ weight s n t p :=
  mul_nonneg (seedCoefficient_nonneg _ _) (seedCoefficient_nonneg _ _)

theorem weight_continuous (s : ℝ) (n : Plane) (t : ℝ) : Continuous (weight s n t) := by
  have hc : Continuous sq := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have h := (seedCoefficient_contDiff s).continuous.comp hc
  exact (h.comp (continuous_id.sub continuous_const)).mul
    (h.comp (continuous_id.add continuous_const))

/-- Euclidean support estimate obtained by adding the two disk inequalities. -/
theorem overlap (hn : sq n = 1) {p : Plane} (hp : weight s n t p ≠ 0) :
    sq p < s^2 - t^2 := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp
  have h₁ : sq (p - t • n) < s^2 := lt_of_not_ge fun h => ha (seedCoefficient_zero h)
  have h₂ : sq (p + t • n) < s^2 := lt_of_not_ge fun h => hb (seedCoefficient_zero h)
  have he : sq (p - t • n) + sq (p + t • n) = 2 * (sq p + t^2 * sq n) := by
    simp [sq]
    ring
  rw [hn] at he
  linarith

theorem weight_support (hn : sq n = 1) (s t : ℝ) (p : Plane)
    (hp : weight s n t p ≠ 0) : ‖p‖ ≤ radius s t := by
  have h := overlap hn hp
  unfold sq at h
  have hx : |p.1| ≤ Real.sqrt (s^2 - t^2) := Real.abs_le_sqrt (by linarith [sq_nonneg p.2])
  have hy : |p.2| ≤ Real.sqrt (s^2 - t^2) := Real.abs_le_sqrt (by linarith [sq_nonneg p.1])
  simpa only [Prod.norm_def,Real.norm_eq_abs,radius] using max_le hx hy

theorem weight_integrable (hn : sq n = 1) (s t : ℝ) : Integrable (weight s n t) :=
  (weight_continuous s n t).integrable_of_hasCompactSupport
    (hasCompactSupport_of_support_bound (weight_support hn s t))

theorem mass_pos (hn : sq n = 1) (ht : 0 < t) (hts : t < s) : 0 < mass s n t := by
  have h : sq (t • n) = t^2 := by
    calc
      _ = t^2 * sq n := by simp [sq]; ring
      _ = _ := by rw [hn,mul_one]
  have h₀ : sq (-(t • n)) = sq (t • n) := by simp [sq]
  have hp : 0 < weight s n t 0 := by
    rw [weight,zero_sub,zero_add,h₀,h]
    have hlt := pow_lt_pow_left₀ hts ht.le (by decide : (2:ℕ) ≠ 0)
    exact mul_pos (seedCoefficient_pos hlt) (seedCoefficient_pos hlt)
  exact integral_pos_of_integrable_nonneg_nonzero (weight_continuous s n t)
    (weight_integrable hn s t) (weight_nonneg s n t) hp.ne'

theorem density_integrable (hn : sq n = 1) (s t : ℝ) : Integrable (density s n t) :=
  (weight_integrable hn s t).div_const _

theorem density_nonneg (hn : sq n = 1) (ht : 0 < t) (hts : t < s) (p : Plane) :
    0 ≤ density s n t p :=
  div_nonneg (weight_nonneg s n t p) (mass_pos hn ht hts).le

theorem density_mass (hn : sq n = 1) (ht : 0 < t) (hts : t < s) :
    (∫ p, density s n t p) = 1 := by
  unfold density
  rw [integral_div]
  exact div_self (mass_pos hn ht hts).ne'

theorem kernel_formula (hn : sq n = 1) (ht : 0 < t) (hts : t < s) (j : Entry) (p : Plane) :
    kernel s n t j p = density s n t p * (projection n j - projection p j / t^2) := by
  rw [kernel,mixed_formula,density]
  have hm := mass_pos hn ht hts
  field_simp
  ring

theorem kernel_support (hn : sq n = 1) (s t : ℝ) (j : Entry) (p : Plane)
    (hp : kernel s n t j p ≠ 0) : ‖p‖ ≤ radius s t := by
  apply weight_support hn s t p
  intro hw
  exact hp (by simp [kernel,mixed_formula,hw])

theorem kernel_integrable (hn : sq n = 1) (s t : ℝ) (j : Entry) :
    Integrable (kernel s n t j) := by
  have hp : Continuous (fun p : Plane => projection p j) := by
    cases j <;> simp only [projection] <;> fun_prop
  have hc : Continuous (kernel s n t j) := by
    simp only [show kernel s n t j = fun p =>
      -(2 * weight s n t p * (projection p j - t^2 * projection n j)) /
        (2 * t^2 * mass s n t) from funext fun p => by rw [kernel,mixed_formula]]
    exact ((continuous_const.mul (weight_continuous s n t)).mul
      (hp.sub continuous_const)).neg.div_const _
  exact hc.integrable_of_hasCompactSupport
    (hasCompactSupport_of_support_bound (kernel_support hn s t j))

theorem projection_le (p : Plane) (j : Entry) : |projection p j| ≤ sq p := by
  cases j
  · rw [projection,abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [projection,abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [projection,abs_neg,abs_le,sq]
    constructor <;> nlinarith [sq_nonneg (p.1+p.2),sq_nonneg (p.1-p.2)]

end Planar.Overlap
