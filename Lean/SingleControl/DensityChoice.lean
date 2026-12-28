module

public import Planar.Arcs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Standard bumps on independently chosen wall arcs

The product of the two distances to the endpoints, divided by the
square of the length, gives a smooth argument for the flat exponential.
In signed arclength this is exactly the bump of Section 2.2.
-/

@[expose] public noncomputable section
namespace SingleControl.Wall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped ContDiff

/-- The unnormalised bump in an arclength interval. -/
def arcKernel (a b y : ℝ) : ℝ :=
  expNegInvGlue ((y-a)*(b-y)/(b-a)^2)

private theorem kernel_smooth (a b : ℝ) : ContDiff ℝ ∞ (arcKernel a b) :=
  expNegInvGlue.contDiff.comp
    (((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)).div_const _)

variable {a b y : ℝ}

private theorem inside_pos (hy : y ∈ Ioo a b) :
    0 < (y-a)*(b-y)/(b-a)^2 :=
  div_pos (mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
    (pow_pos (sub_pos.mpr (hy.1.trans hy.2)) 2)

private theorem kernel_off (hab : a < b) (hy : y ∉ Ioo a b) : arcKernel a b y = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  by_cases h : a < y
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
      (sub_nonpos.mpr (le_of_not_gt fun e => hy ⟨h,e⟩))
  · have ha := le_of_not_gt h
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (sub_nonneg.mpr (ha.trans hab.le))

private theorem kernel_mass_pos (hab : a < b) : 0 < ∫ y, arcKernel a b y := by
  have hc : HasCompactSupport (arcKernel a b) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
    exact fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (kernel_off hab h))
  obtain ⟨y,hy⟩ := nonempty_Ioo.mpr hab
  exact (kernel_smooth a b).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc
    (fun _ => expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (inside_pos hy)).ne'

/-- A density with unit integral in the original arclength coordinate. -/
def standardBump (a b y : ℝ) : ℝ := arcKernel a b y / ∫ x, arcKernel a b x

theorem standardBump_smooth (a b : ℝ) : ContDiff ℝ ∞ (standardBump a b) :=
  (kernel_smooth a b).div_const _

theorem standardBump_pos (hy : y ∈ Ioo a b) : 0 < standardBump a b y :=
  div_pos (expNegInvGlue.pos_of_pos (inside_pos hy)) (kernel_mass_pos (hy.1.trans hy.2))

theorem standardBump_off (hab : a < b) (hy : y ∉ Ioo a b) : standardBump a b y = 0 := by
  rw [standardBump, kernel_off hab hy, zero_div]

theorem standardBump_mass (hab : a < b) : (∫ y, standardBump a b y) = 1 := by
  unfold standardBump
  rw [integral_div, div_self (kernel_mass_pos hab).ne']

/-- In signed arclength from the midpoint the exponent has numerator −4.
The same positive constant works for every point of the arc. -/
theorem standardBump_formula (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, standardBump a b ((a+b)/2+s) =
      if |s| < (b-a)/2 then C * Real.exp (-4/(1-4*s^2/(b-a)^2)) else 0 := by
  refine ⟨(∫ x, arcKernel a b x)⁻¹, inv_pos.mpr (kernel_mass_pos hab), ?_⟩
  intro s
  have hi : |s| < (b-a)/2 ↔ (a+b)/2+s ∈ Ioo a b := by
    rw [abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  split
  · next hs =>
      have h := inside_pos (hi.mp hs)
      have he : ((a+b)/2+s-a)*(b-((a+b)/2+s))/(b-a)^2 =
          (1-4*s^2/(b-a)^2)/4 := by
        have hne := (sub_pos.mpr hab).ne'
        field_simp
        ring
      rw [standardBump, arcKernel, expNegInvGlue, ite_eq_right h.not_ge,
        he, inv_div, neg_div, div_eq_mul_inv, mul_comm]
  · next hs => exact standardBump_off hab (mt hi.mpr hs)

/-- The two bumps keep their respective lengths and have independent normalisations. -/
def standardDensities {Ω Γ : Set Plane} (c : Arcs Ω Γ) : Densities c where
  u := standardBump 0 c.L
  v := standardBump c.d c.e
  smooth_u := standardBump_smooth _ _
  smooth_v := standardBump_smooth _ _
  in_pos _ hy := standardBump_pos hy
  in_off _ hy := standardBump_off c.pos hy
  out_pos _ hy := standardBump_pos hy
  out_off _ hy := standardBump_off c.length_pos hy
  mass_u := standardBump_mass c.pos
  mass_v := standardBump_mass c.length_pos

theorem choose_densities {Ω Γ : Set Plane} (c : Arcs Ω Γ) : Nonempty (Densities c) :=
  ⟨standardDensities c⟩

end SingleControl.Wall
