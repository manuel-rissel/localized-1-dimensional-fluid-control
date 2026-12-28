module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Cutoff
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Radial cutoffs in unit-period coordinates

Here `s` is a fifth of the support radius. The two choices of core radius
are 4s for A and 5s/2 for M. The physical distance in the exponent is 2π
times the distance on the unit-period chart. Using q as the argument
allows the radial calculus to be applied even at the centre.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.RadialCutoffs
open FlowAnalysis.Cutoff
open scoped Topology

def χ (b B r : ℝ) : ℝ := theta (B-r) / (theta (B-r) + theta (r-b))

theorem χ_smooth {b B : ℝ} (hb : b < B) : ContDiff ℝ (⊤ : ℕ∞) (χ b B) := by
  have hl : ContDiff ℝ (⊤ : ℕ∞) (fun r => theta (B-r)) :=
    theta_contDiff.comp (contDiff_const.sub contDiff_id)
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun r => theta (r-b)) :=
    theta_contDiff.comp (contDiff_id.sub contDiff_const)
  refine hl.div (hl.add hr) (fun r => ne_of_gt ?_)
  by_cases h : r < B
  · exact add_pos_of_pos_of_nonneg (theta_pos (by linarith)) (theta_nonneg _)
  · exact add_pos_of_nonneg_of_pos (theta_nonneg _) (theta_pos (by linarith))

theorem χ_one {b B r : ℝ} (hb : b < B) (h : r ≤ b) : χ b B r = 1 := by
  simp [χ, theta_zero (sub_nonpos.mpr h), (theta_pos (sub_pos.mpr (h.trans_lt hb))).ne']

theorem χ_zero {b B r : ℝ} (h : B ≤ r) : χ b B r = 0 := by
  simp [χ, theta_zero (sub_nonpos.mpr h)]

def core (o : Bool) (s : ℝ) := if o then 4*s else 5*s/2
def rho (o : Bool) (s q : ℝ) :=
  χ (2*Real.pi * core o s) (2*Real.pi * (5*s)) (2*Real.pi * Real.sqrt q)

theorem core_bounds (o : Bool) {s : ℝ} (hs : 0 < s) :
    0 < core o s ∧ core o s < 5*s := by
  cases o <;> simp only [core, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

theorem rho_eq_one (o : Bool) {s q : ℝ} (hs : 0 < s) (hq : q ≤ (core o s)^2) :
    rho o s q = 1 :=
  χ_one (mul_lt_mul_of_pos_left (core_bounds o hs).2 (by positivity))
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨(core_bounds o hs).1.le,hq⟩)
      (by positivity))

theorem rho_eq_zero (o : Bool) {s q : ℝ} (hq : 25*s^2 ≤ q) : rho o s q = 0 := by
  apply χ_zero
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : 5*s ≤ |5*s| := le_abs_self _
  rw [← Real.sqrt_sq_eq_abs] at he
  exact he.trans (Real.sqrt_le_sqrt (by nlinarith))

theorem rho_contDiff (o : Bool) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ (⊤ : ℕ∞) (rho o s) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases h : q = 0
  · have hq : q < (core o s)^2 := h.symm ▸ sq_pos_of_pos (core_bounds o hs).1
    apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hq] with y hy
    exact rho_eq_one o hs hy.le
  · exact (χ_smooth (mul_lt_mul_of_pos_left (core_bounds o hs).2
      (by positivity : 0 < 2*Real.pi))).contDiffAt.comp q
      (contDiffAt_const.mul (Real.contDiffAt_sqrt h))

theorem outer_formula {a q : ℝ} :
    rho true (a/2) q =
      χ (2*(2*Real.pi*a)) (5*(2*Real.pi*a)/2) (2*Real.pi*Real.sqrt q) := by
  simp only [rho,core,↓reduceIte]
  congr 1 <;> ring

theorem medium_formula {a q : ℝ} :
    rho false (a/50) q =
      χ ((2*Real.pi*a)/20) ((2*Real.pi*a)/10) (2*Real.pi*Real.sqrt q) := by
  simp only [rho,core,Bool.false_eq_true,↓reduceIte]
  congr 1 <;> ring

def largeV (o : Bool) (a cx cy : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-rho o a ((p.1 - cx) ^ 2 + (p.2 - cy) ^ 2) * (p.2 - cy),
    rho o a ((p.1 - cx) ^ 2 + (p.2 - cy) ^ 2) * (p.1 - cx))

/-- Pointwise vanishing at and outside the support radius `5a`. -/
theorem largeV_zero_of_outside (o : Bool) {a cx cy : ℝ} {p : ℝ × ℝ}
    (hp : 25 * a ^ 2 ≤ (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2) :
    largeV o a cx cy p = 0 := by
  simp [largeV, rho_eq_zero o hp]

/-- Topological support lies in the genuine closed coordinate disk.
The squared-distance expression avoids confusing the Euclidean disk with
Mathlib's maximum-norm metric on a product of two real normed spaces. -/
theorem largeV_tsupport_subset (o : Bool) (a cx cy : ℝ) :
    tsupport (largeV o a cx cy) ⊆
      {p : ℝ × ℝ | (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 ≤ 25 * a ^ 2} := by
  apply closure_minimal
  · intro p hp
    by_contra hn
    have hz := largeV_zero_of_outside o (le_of_lt (lt_of_not_ge hn))
    exact hp hz
  · exact isClosed_le
      (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)) continuous_const

/-- On the common unit-cutoff region the field is exactly `J(p-c)`. -/
theorem largeV_eq_rotation (o : Bool) {a cx cy : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp : (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 ≤ (core o a)^2) :
    largeV o a cx cy p = (-(p.2 - cy), p.1 - cx) := by
  simp [largeV, rho_eq_one o ha hp]


/-- The actual two-coordinate large profile is infinitely differentiable. -/
theorem largeV_contDiff (o : Bool) {a : ℝ} (ha : 0 < a) (cx cy : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (largeV o a cx cy) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2) :=
    ((contDiff_fst.sub contDiff_const).pow 2).add
      ((contDiff_snd.sub contDiff_const).pow 2)
  have hr := (rho_contDiff o ha).comp hd
  exact (hr.neg.mul (contDiff_snd.sub contDiff_const)).prodMk
    (hr.mul (contDiff_fst.sub contDiff_const))

/-- Compact support of the actual large profile in Euclidean coordinates. -/
theorem largeV_hasCompactSupport (o : Bool) {a : ℝ} (ha : 0 < a) (cx cy : ℝ) :
    HasCompactSupport (largeV o a cx cy) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (cx - 5 * a) (cx + 5 * a) ×ˢ
      Set.Icc (cy - 5 * a) (cy + 5 * a))
    (isCompact_Icc.prod isCompact_Icc)
  intro p hp
  have hq := largeV_tsupport_subset o a cx cy (subset_tsupport (largeV o a cx cy) hp)
  change (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 ≤ 25 * a ^ 2 at hq
  have hx : |p.1 - cx| ≤ 5 * a := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (p.2 - cy)]) (by positivity)
  have hy : |p.2 - cy| ≤ 5 * a := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (p.1 - cx)]) (by positivity)
  rcases abs_le.mp hx with ⟨hx1, hx2⟩
  rcases abs_le.mp hy with ⟨hy1, hy2⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end ControlFoundations.RadialCutoffs
