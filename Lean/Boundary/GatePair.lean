module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Profiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Smooth normalized inlet and outlet densities

The analytic construction uses support, positivity and mass on two label
intervals. No translation relation or reflection symmetry is required.
The time pulse remains the fixed pulse of `Boundary.Profiles`.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Filter

/-- Normalized second profile. An invertible change of the two scalar
controls puts the ratio of normal velocities strictly between one and two.
The vorticity trace is an independent smooth function supported on the inlet. -/
structure SecondGate (f g : ℝ → ℝ) where
  q : ℝ → ℝ
  v : ℝ → ℝ
  r : ℝ → ℝ
  q_smooth : ContDiff ℝ (⊤ : ℕ∞) q
  v_smooth : ContDiff ℝ (⊤ : ℕ∞) v
  r_continuous : Continuous r
  r_mem : ∀ y ∈ Ioo (1:ℝ) 2, r y ∈ Ioo (1:ℝ) 2
  q_in : ∀ y ∈ Ioo (1:ℝ) 2, q y = -(r y * f y)
  q_out : ∀ y ∈ Ioo (3:ℝ) 4, 0 < q y ∧ q y < 4 * g y
  q_off : ∀ y ∉ Ioo (1:ℝ) 2 ∪ Ioo (3:ℝ) 4, q y = 0
  v_off : ∀ y ∉ Ioo (1:ℝ) 2, v y = 0
  v_ne : ∃ y, v y ≠ 0
  q_flux : (∫ y, q y) = 0

/-- The two spatial densities in normalized labels. Both have unit mass. -/
class GatePair where
  f : ℝ → ℝ
  g : ℝ → ℝ
  f_smooth : ContDiff ℝ (⊤ : ℕ∞) f
  g_smooth : ContDiff ℝ (⊤ : ℕ∞) g
  f_pos : ∀ y ∈ Ioo (1:ℝ) 2, 0 < f y
  f_off : ∀ y ∉ Ioo (1:ℝ) 2, f y = 0
  g_pos : ∀ y ∈ Ioo (3:ℝ) 4, 0 < g y
  g_off : ∀ y ∉ Ioo (3:ℝ) 4, g y = 0
  f_mass : (∫ y, f y) = 1
  g_mass : (∫ y, g y) = 1
  extra : Option (SecondGate f g) := none

namespace GatePair

/-- The original symmetric pair, used for the fixed-profile statement. -/
@[instance_reducible] def symmetric : GatePair :=
  ⟨Profiles.f, Profiles.g, Profiles.f_smooth, Profiles.g_smooth, Profiles.f_pos,
    Profiles.f_off, Profiles.g_pos, Profiles.g_off, Profiles.f_mass, Profiles.g_mass, none⟩

variable [pair : GatePair]

def meanLabel : ℝ := ∫ y, y * f y

theorem f_nonneg (y : ℝ) : 0 ≤ f y := by
  by_cases h : y ∈ Ioo (1:ℝ) 2
  · exact (f_pos y h).le
  · exact (f_off y h).symm.le

theorem g_nonneg (y : ℝ) : 0 ≤ g y := by
  by_cases h : y ∈ Ioo (3:ℝ) 4
  · exact (g_pos y h).le
  · exact (g_off y h).symm.le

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

theorem meanLabel_bounds : 1 < meanLabel ∧ meanLabel < 2 := by
  have h₁ : 0 < ∫ y, y * f y - f y := by
    have hc : Continuous (fun y => y * f y - f y) :=
      (continuous_id.mul f_smooth.continuous).sub f_smooth.continuous
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((HasCompactSupport.mul_left (f := id) f_compact).sub f_compact) ?_
      (x := 3/2) ?_
    · intro y
      by_cases h : y ∈ Ioo (1:ℝ) 2
      · exact sub_nonneg.mpr (le_mul_of_one_le_left (f_nonneg _) h.1.le)
      · simp [f_off y h]
    · linarith [f_pos (3/2) (by constructor <;> norm_num)]
  have h₂ : 0 < ∫ y, 2 * f y - y * f y := by
    have hc : Continuous (fun y => 2 * f y - y * f y) :=
      (continuous_const.mul f_smooth.continuous).sub (continuous_id.mul f_smooth.continuous)
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((HasCompactSupport.mul_left (f := fun _ => (2:ℝ)) f_compact).sub
      (HasCompactSupport.mul_left (f := id) f_compact)) ?_ (x := 3/2) ?_
    · intro y
      by_cases h : y ∈ Ioo (1:ℝ) 2
      · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right h.2.le (f_nonneg _))
      · simp [f_off y h]
    · linarith [f_pos (3/2) (by constructor <;> norm_num)]
  rw [integral_sub moment_integrable f_integrable,f_mass] at h₁
  rw [integral_sub (f_integrable.const_mul 2) moment_integrable,
    integral_const_mul,f_mass,mul_one] at h₂
  exact ⟨sub_pos.mp h₁,sub_pos.mp h₂⟩

/-- The prescribed pair of profiles in normalized coordinates. -/
def standardSecond : SecondGate f g where
  q y := meanLabel * g y - y * f y
  v := f
  r := id
  q_smooth := (contDiff_const.mul g_smooth).sub (contDiff_id.mul f_smooth)
  v_smooth := f_smooth
  r_continuous := continuous_id
  r_mem _ hy := hy
  q_in y hy := by
    have hg := g_off y (by rintro ⟨hl,_⟩; linarith [hy.2])
    simp [hg]
  q_out y hy := by
    have hf := f_off y (by rintro ⟨_,hr⟩; linarith [hy.1])
    rw [hf,mul_zero,sub_zero]
    exact ⟨mul_pos (zero_lt_one.trans meanLabel_bounds.1) (g_pos y hy),
      mul_lt_mul_of_pos_right (by linarith [meanLabel_bounds.2]) (g_pos y hy)⟩
  q_off y hy := by
    simp [f_off y (fun h => hy (Or.inl h)),g_off y (fun h => hy (Or.inr h))]
  v_off := f_off
  v_ne := ⟨3/2,(f_pos _ (by constructor <;> norm_num)).ne'⟩
  q_flux := by
    rw [integral_sub (g_integrable.const_mul _) moment_integrable,integral_const_mul,
      g_mass,mul_one]
    exact sub_self meanLabel

def second : SecondGate f g := extra.getD standardSecond

def ratio : ℝ → ℝ := second.r
def trace : ℝ → ℝ := second.v
def cut (y : ℝ) : ℝ := inletThreshold (ratio y)

theorem ratio_mem (y : ℝ) (hy : y ∈ Ioo (1:ℝ) 2) : ratio y ∈ Ioo (1:ℝ) 2 :=
  second.r_mem _ hy

theorem ratio_closed {y : ℝ} (hy : y ∈ Icc (1:ℝ) 2) : ratio y ∈ Icc (1:ℝ) 2 := by
  have hm : MapsTo ratio (Ioo (1:ℝ) 2) (Ioo 1 2) := fun y => ratio_mem y
  have hh := hm.closure second.r_continuous
  rw [closure_Ioo (by norm_num : (1:ℝ) ≠ 2)] at hh
  exact hh hy

theorem cut_mem {y : ℝ} (hy : y ∈ Ioo (1:ℝ) 2) : cut y ∈ Ioo (1/2:ℝ) (3/4) :=
  inletThreshold_mem (ratio_mem _ hy)

theorem cut_continuous : Continuous cut :=
  (show Continuous inletThreshold from continuous_const.sub (continuous_id.div_const _)).comp
    second.r_continuous

theorem trace_smooth : ContDiff ℝ (⊤ : ℕ∞) trace := second.v_smooth

theorem trace_off (y : ℝ) (hy : y ∉ Ioo (1:ℝ) 2) : trace y = 0 := second.v_off y hy

theorem trace_compact : HasCompactSupport trace := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1:ℝ)) (b := 2)) ?_
  exact fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (trace_off y h))

/-- The first pair controls normal flux only. -/
def P₁ (y : ℝ) : ℝ × ℝ := (g y - f y, 0)

/-- The second pair couples normal flux and boundary vorticity. -/
def P₂ (y : ℝ) : ℝ × ℝ := (second.q y, trace y)

theorem P₁_smooth : ContDiff ℝ (⊤ : ℕ∞) P₁ :=
  (g_smooth.sub f_smooth).prodMk contDiff_const

theorem P₂_smooth : ContDiff ℝ (⊤ : ℕ∞) P₂ :=
  second.q_smooth.prodMk trace_smooth

theorem P₁_flux : (∫ y, (P₁ y).1) = 0 := by
  change (∫ y, g y - f y) = 0
  rw [integral_sub g_integrable f_integrable,g_mass,f_mass,sub_self]

theorem P₂_flux : (∫ y, (P₂ y).1) = 0 := second.q_flux

theorem P₂_off (y : ℝ) (hi : y ∉ Ioo (1:ℝ) 2) (ho : y ∉ Ioo (3:ℝ) 4) : P₂ y = 0 :=
  Prod.ext (second.q_off y (by simp [hi,ho])) (trace_off y hi)

theorem P₂_inlet (y : ℝ) (hy : y ∈ Ioc (1:ℝ) 2) :
    (P₂ y).1 = -(ratio y * f y) := by
  rcases hy.2.eq_or_lt with h|h
  · subst y
    simp [P₂_off 2 (by norm_num) (by norm_num),f_off 2 (by norm_num)]
  · exact second.q_in y ⟨hy.1,h⟩

theorem pair_independent (a b : ℝ) (h : ∀ y, a • P₁ y + b • P₂ y = 0) :
    a = 0 ∧ b = 0 := by
  have hp := f_pos (3/2) (by constructor <;> norm_num)
  have hq := g_off (3/2) (by norm_num)
  have hb : b = 0 := by
    obtain ⟨y,hy⟩ := second.v_ne
    have h₂ := congrArg Prod.snd (h y)
    have hz : b * trace y = 0 := by simpa [P₁,P₂] using h₂
    exact (mul_eq_zero.mp hz).resolve_right hy
  have h₁ := congrArg Prod.fst (h (3/2))
  have hz : a * (-f (3/2)) = 0 := by simpa [P₁,P₂,hq,hb] using h₁
  exact ⟨(mul_eq_zero.mp hz).resolve_right (neg_ne_zero.mpr hp.ne'),hb⟩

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
  exact hy (P₂_off y (by rintro ⟨hl,hr⟩; exact hn (by constructor <;> linarith))
    (by rintro ⟨hl,hr⟩; exact hn (by constructor <;> linarith)))

theorem P₁_compact : HasCompactSupport P₁ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) P₁_localized

theorem P₂_compact : HasCompactSupport P₂ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) P₂_localized

theorem zero_flux (α β : ℝ) : (∫ y, (α • P₁ y + β • P₂ y).1) = 0 :=
  by
    have h₁ : Integrable (fun y => (P₁ y).1) := g_integrable.sub f_integrable
    have h₂ : Integrable (fun y => (P₂ y).1) :=
      P₂_smooth.continuous.fst.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          (fun y hy => P₂_localized (subset_tsupport _ (fun h => hy (congrArg Prod.fst h)))))
    simp only [Prod.fst_add, Prod.smul_fst,smul_eq_mul]
    rw [integral_add (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
      P₁_flux,P₂_flux]
    simp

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

theorem inlet_flux (y : ℝ) (hy : y ∈ Ioo (1:ℝ) 2) :
    (P₁ y).1 = -f y ∧ (P₂ y).1 = -(ratio y * f y) ∧
      (P₁ y).1 - (P₂ y).1 / 4 < 0 := by
  have h₁ : (P₁ y).1 = -f y := by
    simp [P₁,g_off y (by rintro ⟨hl,_⟩; linarith [hy.2])]
  have h₂ := P₂_inlet y (Ioo_subset_Ioc_self hy)
  refine ⟨h₁,h₂,?_⟩
  rw [h₁,h₂]
  nlinarith [mul_pos (show 0 < 4 - ratio y by linarith [(ratio_mem y hy).2]) (f_pos y hy)]

theorem outlet_flux (y : ℝ) (hy : y ∈ Ioo (3:ℝ) 4) :
    (P₁ y).1 = g y ∧ 0 < (P₂ y).1 ∧
      0 < (P₁ y).1 - (P₂ y).1 / 4 := by
  have h₁ : (P₁ y).1 = g y := by
    simp [P₁,f_off y (by rintro ⟨_,hr⟩; linarith [hy.1])]
  have h₂ : 0 < (P₂ y).1 ∧ (P₂ y).1 < 4 * g y := second.q_out _ hy
  exact ⟨h₁,h₂.1,by linarith [h₂.2]⟩

theorem cut_density_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => cut y * f y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x < 3
  · refine (f_smooth.add (P₂_smooth.fst.div_const 4)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    by_cases hi : y ∈ Ioo (1:ℝ) 2
    · rw [(inlet_flux _ hi).2.1]
      unfold cut inletThreshold
      ring
    · rw [P₂_off y hi (fun h => hy.not_ge h.1.le),f_off y hi]
      simp
  · have hx' : 2 < x := by linarith
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx'] with y hy
    rw [f_off y (fun h => hy.not_ge h.2.le),mul_zero]

end GatePair
end LocalizedBoundary
