module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Primitive
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two boundary profiles in normalized arclength

On a common arclength chart choose the inlet (1,2) and the outlet (3,4).
The bump, normalization, first moment, and the two profiles are
fixed independently of all fluid data. Both fluxes vanish after integration.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.Profiles

open Set MeasureTheory

/-- The unnormalized inlet bump, flat at both ends. -/
def bump (y : ℝ) := expNegInvGlue (y - 1) * expNegInvGlue (2 - y)

theorem bump_smooth : ContDiff ℝ (⊤ : ℕ∞) bump :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem bump_nonneg (y : ℝ) : 0 ≤ bump y :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem bump_pos (y : ℝ) (hy : y ∈ Ioo (1:ℝ) 2) : 0 < bump y :=
  mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr hy.1))
    (expNegInvGlue.pos_of_pos (sub_pos.mpr hy.2))

theorem bump_off (y : ℝ) (hy : y ∉ Ioo (1:ℝ) 2) : bump y = 0 := by
  unfold bump
  by_cases h : 1 < y
  · have hr : 2 ≤ y := le_of_not_gt (fun e => hy ⟨h,e⟩)
    rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hr),mul_zero]
  · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)),zero_mul]

theorem bump_compact : HasCompactSupport bump := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1:ℝ)) (b := 2))
  exact fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (bump_off y h))

theorem mass_pos : 0 < ∫ y, bump y :=
  bump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    bump_compact bump_nonneg (bump_pos (3/2) (by constructor <;> norm_num)).ne'

/-- Inlet density with integral one. -/
def f (y : ℝ) := bump y / ∫ x, bump x

/-- The outlet uses a translate of the inlet density. -/
def g (y : ℝ) := f (y - 2)

/-- First moment of the inlet label λ(y)=y. -/
def meanLabel : ℝ := ∫ y, y * f y

theorem f_smooth : ContDiff ℝ (⊤ : ℕ∞) f := bump_smooth.div_const _

theorem g_smooth : ContDiff ℝ (⊤ : ℕ∞) g := f_smooth.comp (contDiff_id.sub contDiff_const)

theorem f_pos (y : ℝ) (hy : y ∈ Ioo (1:ℝ) 2) : 0 < f y :=
  div_pos (bump_pos y hy) mass_pos

theorem f_off (y : ℝ) (hy : y ∉ Ioo (1:ℝ) 2) : f y = 0 := by
  rw [f,bump_off y hy,zero_div]

theorem f_nonneg (y : ℝ) : 0 ≤ f y := div_nonneg (bump_nonneg y) mass_pos.le

theorem g_nonneg (y : ℝ) : 0 ≤ g y := f_nonneg _

theorem g_pos (y : ℝ) (hy : y ∈ Ioo (3:ℝ) 4) : 0 < g y := by
  rcases hy with ⟨hl,hr⟩
  exact f_pos _ (by constructor <;> linarith)

theorem g_off (y : ℝ) (hy : y ∉ Ioo (3:ℝ) 4) : g y = 0 := by
  apply f_off
  rintro ⟨hl,hr⟩
  exact hy (by constructor <;> linarith)

theorem f_mass : (∫ y, f y) = 1 := by
  unfold f
  rw [integral_div,div_self mass_pos.ne']

theorem g_mass : (∫ y, g y) = 1 := by
  unfold g
  rw [integral_sub_right_eq_self,f_mass]

theorem f_support : Function.support f = Ioo (1:ℝ) 2 := by
  ext y
  exact ⟨fun h => by_contra fun e => h (f_off y e), fun h => (f_pos y h).ne'⟩

theorem g_support : Function.support g = Ioo (3:ℝ) 4 := by
  ext y
  exact ⟨fun h => by_contra fun e => h (g_off y e), fun h => (g_pos y h).ne'⟩

theorem f_compact : HasCompactSupport f := by
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (f_support.subset.trans Ioo_subset_Icc_self)

theorem g_compact : HasCompactSupport g := by
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (g_support.subset.trans Ioo_subset_Icc_self)

theorem f_integrable : Integrable f := f_smooth.continuous.integrable_of_hasCompactSupport f_compact

theorem g_integrable : Integrable g := g_smooth.continuous.integrable_of_hasCompactSupport g_compact

theorem moment_integrable : Integrable (fun y => y * f y) :=
  (continuous_id.mul f_smooth.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (f := id) f_compact)

/-- The first pair controls normal flux only. -/
def P₁ (y : ℝ) : ℝ × ℝ := (g y - f y, 0)

/-- The second pair couples normal flux and boundary vorticity. -/
def P₂ (y : ℝ) : ℝ × ℝ := (meanLabel * g y - y * f y, f y)

theorem P₁_smooth : ContDiff ℝ (⊤ : ℕ∞) P₁ :=
  (g_smooth.sub f_smooth).prodMk contDiff_const

theorem P₂_smooth : ContDiff ℝ (⊤ : ℕ∞) P₂ :=
  ((contDiff_const.mul g_smooth).sub (contDiff_id.mul f_smooth)).prodMk f_smooth

theorem P₁_flux : (∫ y, (P₁ y).1) = 0 := by
  change (∫ y, g y - f y) = 0
  rw [integral_sub g_integrable f_integrable,g_mass,f_mass,sub_self]

theorem P₂_flux : (∫ y, (P₂ y).1) = 0 := by
  change (∫ y, meanLabel * g y - y * f y) = 0
  rw [integral_sub (g_integrable.const_mul _) moment_integrable,integral_const_mul,
      g_mass,mul_one]
  exact sub_self meanLabel

theorem pair_independent (a b : ℝ) (h : ∀ y, a • P₁ y + b • P₂ y = 0) :
    a = 0 ∧ b = 0 := by
  have hp := f_pos (3/2) (by constructor <;> norm_num)
  have hq := g_off (3/2) (by norm_num)
  have hb : b = 0 := by
    have h₂ := congrArg Prod.snd (h (3/2))
    have hz : b * f (3/2) = 0 := by simpa [P₁,P₂] using h₂
    exact (mul_eq_zero.mp hz).resolve_right hp.ne'
  have h₁ := congrArg Prod.fst (h (3/2))
  have hz : a * (-f (3/2)) = 0 := by simpa [P₁,P₂,hq,hb] using h₁
  exact ⟨(mul_eq_zero.mp hz).resolve_right (neg_ne_zero.mpr hp.ne'),hb⟩

/-- The same normalization gives a pulse supported on one unit interval. -/
def ρ (t : ℝ) := f (t + 1)

theorem ρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ :=
  f_smooth.comp (contDiff_id.add contDiff_const)

theorem ρ_support : Function.support ρ = Ioo (0:ℝ) 1 := by
  ext t
  change t + 1 ∈ Function.support f ↔ _
  rw [f_support]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem ρ_mass : (∫ y, ρ y) = 1 := by
  unfold ρ
  rw [integral_add_right_eq_self,f_mass]

theorem ρ_nonneg (y : ℝ) : 0 ≤ ρ y := f_nonneg _

theorem ρ_pos (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : 0 < ρ y := by
  rcases hy with ⟨hl,hr⟩
  exact f_pos _ (by constructor <;> linarith)

theorem ρ_compact : HasCompactSupport ρ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (ρ_support.subset.trans Ioo_subset_Icc_self)

theorem P₁_localized : tsupport P₁ ⊆ Icc (1:ℝ) 4 := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  by_contra hn
  have hf : f y = 0 := f_off y (by rintro ⟨hl,hr⟩; exact hn (by constructor <;> linarith))
  have hg : g y = 0 := g_off y (by rintro ⟨hl,hr⟩; exact hn (by constructor <;> linarith))
  exact hy (by simp [P₁,hf,hg])

theorem P₂_localized : tsupport P₂ ⊆ Icc (1:ℝ) 4 := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  by_contra hn
  have hf : f y = 0 := f_off y (by rintro ⟨hl,hr⟩; exact hn (by constructor <;> linarith))
  have hg : g y = 0 := g_off y (by rintro ⟨hl,hr⟩; exact hn (by constructor <;> linarith))
  exact hy (by simp [P₂,hf,hg])

theorem P₁_compact : HasCompactSupport P₁ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) P₁_localized

theorem P₂_compact : HasCompactSupport P₂ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) P₂_localized

theorem zero_flux (α β : ℝ) : (∫ y, (α • P₁ y + β • P₂ y).1) = 0 :=
  profiles_zero_flux (lam := id) f_integrable g_integrable moment_integrable f_mass g_mass α β

theorem independent : LinearIndependent ℝ ![P₁,P₂] := by
  rw [linearIndependent_fin2]
  change P₂ ≠ 0 ∧ ∀ a : ℝ, a • P₂ ≠ P₁
  constructor
  · intro h
    exact one_ne_zero (pair_independent 0 1 (fun y => by simp [h])).2
  · intro a h
    exact (show (-1:ℝ) ≠ 0 by norm_num) (pair_independent (-1) a (fun y => by
      have h' : a • P₂ y = P₁ y := congrFun h y
      simp [h'])).1

theorem f_reflect (y : ℝ) : f (3 - y) = f y := by
  unfold f
  congr 1
  unfold bump
  rw [show 3 - y - 1 = 2 - y by ring,show 2 - (3 - y) = y - 1 by ring,mul_comm]

/-- For this symmetric choice the mean label is the midpoint. -/
theorem meanLabel_eq : meanLabel = 3/2 := by
  have h : meanLabel = 3 - meanLabel := by
    calc
      meanLabel = ∫ y, (3 - y) * f (3 - y) :=
        (integral_sub_left_eq_self (fun y => y * f y) volume 3).symm
      _ = ∫ y, (3 * f y - y * f y) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by dsimp only; rw [f_reflect,sub_mul]
      _ = 3 - meanLabel := by
        rw [integral_sub (f_integrable.const_mul 3) moment_integrable,integral_const_mul,
          f_mass,mul_one]
        rfl
  linarith

theorem inlet_flux (y : ℝ) (hy : y ∈ Ioo (1:ℝ) 2) :
    (P₁ y).1 = -f y ∧ (P₂ y).1 = -(y * f y) ∧
      (P₁ y).1 - (P₂ y).1 / 4 < 0 := by
  have hg := g_off y (by rintro ⟨hl,_⟩; linarith [hy.2])
  simp only [P₁,P₂,hg,zero_sub,mul_zero,true_and]
  nlinarith [mul_pos (show 0 < 4 - y by linarith [hy.2]) (f_pos y hy)]

theorem outlet_flux (y : ℝ) (hy : y ∈ Ioo (3:ℝ) 4) :
    (P₁ y).1 = g y ∧ (P₂ y).1 = (3/2) * g y ∧
      0 < (P₁ y).1 - (P₂ y).1 / 4 := by
  have hf := f_off y (by rintro ⟨_,hr⟩; linarith [hy.1])
  simp only [P₁,P₂,hf,sub_zero,mul_zero,meanLabel_eq,true_and]
  linarith [g_pos y hy]

/-- The translated and dilated profile in a physical arclength variable.
The factor w⁻¹ preserves the normalization of each inlet and outlet density. -/
def rescale (a w : ℝ) (P : ℝ → ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  w⁻¹ • P ((s - a) / w)

/-- Smoothness, compact localization and compatibility with incompressibility
in an arclength chart. -/
def Admissible (Γ : Set ℝ) (P : ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) P ∧ HasCompactSupport P ∧ tsupport P ⊆ Γ ∧
    (∫ s, (P s).1) = 0

variable {a w : ℝ} {P : ℝ → ℝ × ℝ}

theorem rescale_localized (a : ℝ) (hw : 0 < w) (hP : tsupport P ⊆ Icc (1:ℝ) 4) :
    tsupport (rescale a w P) ⊆ Icc (a+w) (a+4*w) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  have hmem : (s - a) / w ∈ Function.support P := by
    intro hz
    exact hs (by rw [rescale,hz,smul_zero])
  obtain ⟨hl,hr⟩ := hP (subset_closure hmem)
  exact ⟨by linarith [(le_div_iff₀ hw).mp hl], by linarith [(div_le_iff₀ hw).mp hr]⟩

theorem rescale_flux (a : ℝ) (hw : 0 < w) (P : ℝ → ℝ × ℝ) :
    (∫ s, (rescale a w P s).1) = ∫ y, (P y).1 := by
  change (∫ s, w⁻¹ * (P ((s-a)/w)).1) = _
  rw [integral_const_mul,integral_sub_right_eq_self (fun r => (P (r/w)).1) a,
    Measure.integral_comp_div (fun y => (P y).1),abs_of_pos hw,smul_eq_mul,
    ← mul_assoc,inv_mul_cancel₀ hw.ne',one_mul]

theorem rescale_admissible {Γ : Set ℝ} (hw : 0 < w) (hΓ : Icc (a+w) (a+4*w) ⊆ Γ)
    (hp : ContDiff ℝ (⊤ : ℕ∞) P) (hs : tsupport P ⊆ Icc (1:ℝ) 4)
    (hf : (∫ s, (P s).1) = 0) : Admissible Γ (rescale a w P) := by
  have h := rescale_localized a hw hs
  refine ⟨?_,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h,
    h.trans hΓ,(rescale_flux a hw P).trans hf⟩
  exact (show ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => w⁻¹) from contDiff_const).smul (hp.comp ((contDiff_id.sub contDiff_const).div_const w))

theorem rescale_eval (a : ℝ) (hw : 0 < w) (P : ℝ → ℝ × ℝ) (y : ℝ) :
    w • rescale a w P (a + y * w) = P y := by
  rw [rescale,add_sub_cancel_left,mul_div_cancel_right₀ _ hw.ne',smul_inv_smul₀ hw.ne']

theorem rescale_independent (a : ℝ) (hw : 0 < w) :
    LinearIndependent ℝ ![rescale a w P₁,rescale a w P₂] := by
  rw [linearIndependent_fin2]
  obtain ⟨h₁,h₂⟩ := linearIndependent_fin2.mp independent
  change rescale a w P₂ ≠ 0 ∧ ∀ c : ℝ, c • rescale a w P₂ ≠ rescale a w P₁
  constructor
  · intro h
    apply h₁
    funext y
    change P₂ y = 0
    rw [← rescale_eval a hw P₂ y,h,Pi.zero_apply,smul_zero]
  · intro c h
    apply h₂ c
    funext y
    have e : c • rescale a w P₂ (a + y*w) = rescale a w P₁ (a + y*w) :=
      congrFun h _
    change c • P₂ y = P₁ y
    rw [← rescale_eval a hw P₂ y, ← rescale_eval a hw P₁ y, smul_comm c w,e]

/-- The pair fits into any nonempty open set of arclength coordinates. -/
theorem inside_open {Γ : Set ℝ} (ho : IsOpen Γ) (hne : Γ.Nonempty) :
    ∃ a w : ℝ, 0 < w ∧ Admissible Γ (rescale a w P₁) ∧
    Admissible Γ (rescale a w P₂) ∧
    LinearIndependent ℝ ![rescale a w P₁,rescale a w P₂] := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨r,hr,hΓ⟩ := Metric.isOpen_iff.mp ho a ha
  have hw : 0 < r/5 := by linarith
  have hi : Icc (a+r/5) (a+4*(r/5)) ⊆ Γ := by
    rintro y ⟨hl,hr'⟩
    apply hΓ
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  exact ⟨a,r/5,hw,rescale_admissible hw hi P₁_smooth P₁_localized P₁_flux,
    rescale_admissible hw hi P₂_smooth P₂_localized P₂_flux,rescale_independent a hw⟩

end LocalizedBoundary.Profiles
