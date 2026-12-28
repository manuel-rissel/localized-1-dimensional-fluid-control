module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic

@[expose] public section

/-!
# Smooth cutoffs for circular vortices

The glued exponential below is Mathlib's actual `expNegInvGlue`.  Its proved
smoothness is used to verify the quotient cutoff and small-vortex
coefficient, including the transition endpoints.

We explicitly use `(⊤ : ℕ∞)` for infinitely differentiable regularity.
The support results are for coordinates in the Euclidean plane.  No torus
embedding or extension theorem is claimed in this module.
-/

noncomputable section
namespace FlowAnalysis.Cutoff

/-- The function `θ(t)=exp(-1/t)` for `t>0`, and zero otherwise. -/
def theta (t : ℝ) : ℝ := expNegInvGlue t

theorem theta_formula (t : ℝ) :
    theta t = if 0 < t then Real.exp (-1 / t) else 0 := by
  by_cases ht : 0 < t
  · simp [theta, expNegInvGlue, not_le.mpr ht, ht, div_eq_mul_inv]
  · simp [theta, expNegInvGlue, le_of_not_gt ht, ht]

theorem theta_contDiff : ContDiff ℝ (⊤ : ℕ∞) theta :=
  expNegInvGlue.contDiff

theorem theta_nonneg (t : ℝ) : 0 ≤ theta t := expNegInvGlue.nonneg t

theorem theta_pos {t : ℝ} (ht : 0 < t) : 0 < theta t :=
  expNegInvGlue.pos_of_pos ht

theorem theta_zero {t : ℝ} (ht : t ≤ 0) : theta t = 0 :=
  expNegInvGlue.zero_of_nonpos ht

/-- The smooth quotient cutoff. -/
def rho (a q : ℝ) : ℝ :=
  theta (25 * a ^ 2 - q) /
    (theta (25 * a ^ 2 - q) + theta (q - 16 * a ^ 2))

theorem rho_denominator_pos {a : ℝ} (ha : 0 < a) (q : ℝ) :
    0 < theta (25 * a ^ 2 - q) + theta (q - 16 * a ^ 2) := by
  by_cases hq : q < 25 * a ^ 2
  · exact add_pos_of_pos_of_nonneg (theta_pos (by linarith)) (theta_nonneg _)
  · have hasq : 0 < a ^ 2 := sq_pos_of_pos ha
    exact add_pos_of_nonneg_of_pos (theta_nonneg _) (theta_pos (by nlinarith))

theorem rho_contDiff {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (rho a) := by
  have hleft : ContDiff ℝ (⊤ : ℕ∞) (fun q => theta (25 * a ^ 2 - q)) :=
    theta_contDiff.comp (contDiff_const.sub contDiff_id)
  have hright : ContDiff ℝ (⊤ : ℕ∞) (fun q => theta (q - 16 * a ^ 2)) :=
    theta_contDiff.comp (contDiff_id.sub contDiff_const)
  exact hleft.div (hleft.add hright) (fun q => (rho_denominator_pos ha q).ne')

theorem rho_eq_one {a q : ℝ} (ha : 0 < a) (hq : q ≤ 16 * a ^ 2) :
    rho a q = 1 := by
  have hr : theta (q - 16 * a ^ 2) = 0 := theta_zero (by linarith)
  have hl : 0 < theta (25 * a ^ 2 - q) :=
    theta_pos (by nlinarith [sq_pos_of_pos ha])
  simp [rho, hr, ne_of_gt hl]

theorem rho_eq_zero {a q : ℝ} (hq : 25 * a ^ 2 ≤ q) : rho a q = 0 := by
  have hl : theta (25 * a ^ 2 - q) = 0 := theta_zero (by linarith)
  simp [rho, hl]

theorem rho_nonneg {a : ℝ} (ha : 0 < a) (q : ℝ) : 0 ≤ rho a q :=
  div_nonneg (theta_nonneg _) (rho_denominator_pos ha q).le

theorem rho_le_one {a : ℝ} (ha : 0 < a) (q : ℝ) : rho a q ≤ 1 := by
  apply (div_le_one (rho_denominator_pos ha q)).mpr
  exact le_add_of_nonneg_right (theta_nonneg _)

/-- Squared length used to normalize the seed. At zero radius the
auxiliary extension uses scale one. Every constructed seed has R > 0. -/
def seedScale (R : ℝ) : ℝ := if R = 0 then 1 else R ^ 2

theorem seedScale_pos (R : ℝ) : 0 < seedScale R := by
  unfold seedScale
  split
  · exact zero_lt_one
  · exact sq_pos_of_ne_zero (by assumption)

/-- For positive radii the coefficient is λ(1 − q/R²). -/
def seedCoefficient (R q : ℝ) : ℝ := theta ((R ^ 2 - q) / seedScale R)

theorem seedCoefficient_formula {R : ℝ} (hR : 0 < R) (q : ℝ) :
    seedCoefficient R q = theta (1 - q / R^2) := by
  rw [seedCoefficient,seedScale,ite_eq_right hR.ne',
    sub_div,div_self (by positivity : R^2 ≠ 0)]

theorem seedCoefficient_contDiff (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (seedCoefficient R) :=
  theta_contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem seedCoefficient_pos {R q : ℝ} (hq : q < R ^ 2) :
    0 < seedCoefficient R q := theta_pos (div_pos (sub_pos.mpr hq) (seedScale_pos R))

theorem seedCoefficient_zero {R q : ℝ} (hq : R ^ 2 ≤ q) :
    seedCoefficient R q = 0 :=
  theta_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (seedScale_pos R).le)

theorem seedCoefficient_nonneg (R q : ℝ) : 0 ≤ seedCoefficient R q :=
  theta_nonneg _

/-- A centered or translated large vortex, represented by its two coordinates. -/
def largeV (a cx cy : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-rho a ((p.1 - cx) ^ 2 + (p.2 - cy) ^ 2) * (p.2 - cy),
    rho a ((p.1 - cx) ^ 2 + (p.2 - cy) ^ 2) * (p.1 - cx))

/-- Pointwise vanishing at and outside the support radius `5a`. -/
theorem largeV_zero_of_outside {a cx cy : ℝ} {p : ℝ × ℝ}
    (hp : 25 * a ^ 2 ≤ (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2) :
    largeV a cx cy p = 0 := by
  simp [largeV, rho_eq_zero hp]

/-- Topological support lies in the genuine closed coordinate disk.
The squared-distance expression avoids confusing the Euclidean disk with
Mathlib's maximum-norm metric on a product of two real normed spaces. -/
theorem largeV_tsupport_subset (a cx cy : ℝ) :
    tsupport (largeV a cx cy) ⊆
      {p : ℝ × ℝ | (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 ≤ 25 * a ^ 2} := by
  apply closure_minimal
  · intro p hp
    by_contra hn
    have hz := largeV_zero_of_outside (le_of_lt (lt_of_not_ge hn))
    exact hp hz
  · exact isClosed_le
      (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)) continuous_const

/-- On the common unit-cutoff region the field is exactly `J(p-c)`. -/
theorem largeV_eq_rotation {a cx cy : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp : (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 ≤ 16 * a ^ 2) :
    largeV a cx cy p = (-(p.2 - cy), p.1 - cx) := by
  simp [largeV, rho_eq_one ha hp]


/-- The actual two-coordinate large profile is infinitely differentiable. -/
theorem largeV_contDiff {a : ℝ} (ha : 0 < a) (cx cy : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (largeV a cx cy) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2) :=
    ((contDiff_fst.sub contDiff_const).pow 2).add
      ((contDiff_snd.sub contDiff_const).pow 2)
  have hr := (rho_contDiff ha).comp hd
  exact (hr.neg.mul (contDiff_snd.sub contDiff_const)).prodMk
    (hr.mul (contDiff_fst.sub contDiff_const))

/-- Compact support of the actual large profile in Euclidean coordinates. -/
theorem largeV_hasCompactSupport {a : ℝ} (ha : 0 < a) (cx cy : ℝ) :
    HasCompactSupport (largeV a cx cy) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (cx - 5 * a) (cx + 5 * a) ×ˢ
      Set.Icc (cy - 5 * a) (cy + 5 * a))
    (isCompact_Icc.prod isCompact_Icc)
  intro p hp
  have hq := largeV_tsupport_subset a cx cy (subset_tsupport (largeV a cx cy) hp)
  change (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 ≤ 25 * a ^ 2 at hq
  have hx : |p.1 - cx| ≤ 5 * a := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (p.2 - cy)]) (by positivity)
  have hy : |p.2 - cy| ≤ 5 * a := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (p.1 - cx)]) (by positivity)
  rcases abs_le.mp hx with ⟨hx1, hx2⟩
  rcases abs_le.mp hy with ⟨hy1, hy2⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The actual compact small-vortex profile in the coordinate plane. -/
def smallW (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-seedCoefficient R (p.1 ^ 2 + p.2 ^ 2) * p.2,
    seedCoefficient R (p.1 ^ 2 + p.2 ^ 2) * p.1)

theorem smallW_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smallW R) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hr := (seedCoefficient_contDiff R).comp hd
  exact (hr.neg.mul contDiff_snd).prodMk (hr.mul contDiff_fst)

theorem smallW_zero_of_outside {R : ℝ} {p : ℝ × ℝ}
    (hp : R ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : smallW R p = 0 := by
  simp [smallW, seedCoefficient_zero hp]

theorem smallW_tsupport_subset (R : ℝ) :
    tsupport (smallW R) ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} := by
  apply closure_minimal
  · intro p hp
    by_contra hn
    exact hp (smallW_zero_of_outside (le_of_lt (lt_of_not_ge hn)))
  · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2))
      continuous_const

theorem smallW_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (smallW R) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
    (isCompact_Icc.prod isCompact_Icc)
  intro p hp
  have hq := smallW_tsupport_subset R (subset_tsupport (smallW R) hp)
  change p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 at hq
  have hx : |p.1| ≤ R := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg p.2]) hR.le
  have hy : |p.2| ≤ R := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg p.1]) hR.le
  exact ⟨abs_le.mp hx, abs_le.mp hy⟩

/-- All three cutoff coefficients are exactly one on the closed radius-`3a` core. -/
theorem common_core_cutoffs {a x y : ℝ} (ha : 0 < a)
    (hq : x ^ 2 + y ^ 2 ≤ 9 * a ^ 2) :
    rho a (x ^ 2 + y ^ 2) = 1 ∧
      rho a ((x - a) ^ 2 + y ^ 2) = 1 ∧
      rho a (x ^ 2 + (y - a) ^ 2) = 1 := by
  have hx : |x| ≤ 3 * a := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg y]) (by positivity)
  have hy : |y| ≤ 3 * a := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg x]) (by positivity)
  have hxlow := (abs_le.mp hx).1
  have hylow := (abs_le.mp hy).1
  have hax : 0 ≤ a * (x + 3 * a) := mul_nonneg ha.le (by linarith)
  have hay : 0 ≤ a * (y + 3 * a) := mul_nonneg ha.le (by linarith)
  exact ⟨rho_eq_one ha (by nlinarith [sq_nonneg a]),
    rho_eq_one ha (by nlinarith), rho_eq_one ha (by nlinarith)⟩

/-- The identity `V₂−V₀ = a e₁` on the common core. -/
theorem common_core_v2_sub_v0 {a x y : ℝ} (ha : 0 < a)
    (hq : x ^ 2 + y ^ 2 ≤ 9 * a ^ 2) :
    largeV a 0 a (x, y) - largeV a 0 0 (x, y) = (a, 0) := by
  rcases common_core_cutoffs ha hq with ⟨h0, _, h2⟩
  simp only [largeV, sub_zero, h0, h2]
  ext <;> simp

/-- The identity `V₁−V₀ = -a e₂` on the common core. -/
theorem common_core_v1_sub_v0 {a x y : ℝ} (ha : 0 < a)
    (hq : x ^ 2 + y ^ 2 ≤ 9 * a ^ 2) :
    largeV a a 0 (x, y) - largeV a 0 0 (x, y) = (0, -a) := by
  rcases common_core_cutoffs ha hq with ⟨h0, h1, _⟩
  simp only [largeV, sub_zero, h0, h1]
  ext <;> simp


/-- The finite linear combination defining `C_z`. -/
def commonCoreField (a z1 z2 : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (z1 / a) • (largeV a 0 a p - largeV a 0 0 p) -
    (z2 / a) • (largeV a a 0 p - largeV a 0 0 p)

/-- The actual cutoff-based combination equals the prescribed constant vector. -/
theorem commonCoreField_eq {a x y : ℝ} (ha : 0 < a)
    (hq : x ^ 2 + y ^ 2 ≤ 9 * a ^ 2) (z1 z2 : ℝ) :
    commonCoreField a z1 z2 (x, y) = (z1, z2) := by
  rw [commonCoreField, common_core_v2_sub_v0 ha hq, common_core_v1_sub_v0 ha hq]
  ext <;> simp [smul_eq_mul, ne_of_gt ha]

end FlowAnalysis.Cutoff
