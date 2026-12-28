module

public import Boundary.Statement
public import Boundary.Primitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-area pulses in physical time

The duration of a slot ending at time e is r². This file proves
the support, exact integral and uniform primitive assertions for the
scalar signals in the ordinary-pulse construction. Bounds are independent
of the number of slots, even for a different index set at every mesh.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology LocalizedBoundary

/-- The integral starts at time zero, also for a signal supported later. -/
def primitive (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, a s

/-- The unit shapes are smooth on the whole line and vanish near the ends. -/
structure Shape (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) b
  support : tsupport b ⊆ Ioo 0 1
  zero : primitive b 1 = 0

def mass (b : ℝ → ℝ) : ℝ := ∫ s in (0:ℝ)..1, ‖b s‖

theorem mass_nonneg (b : ℝ → ℝ) : 0 ≤ mass b :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)

variable {b : ℝ → ℝ}

theorem Shape.primitive_zero (hb : Shape b) {t : ℝ} (ht : t ∉ Ioo (0:ℝ) 1) :
    primitive b t = 0 := by
  have vanish : ∀ s, s ∉ Ioo (0:ℝ) 1 → b s = 0 := by
    intro s hs
    by_contra hz
    exact hs (hb.support (subset_tsupport b hz))
  rcases le_or_gt t 0 with h|h
  · exact (intervalIntegral.integral_congr (g := fun _ => (0:ℝ))
      (a := 0) (b := t) (by
        rw [uIcc_of_ge h]
        exact fun s hs => vanish s (fun hu => (not_lt_of_ge hs.2) hu.1))).trans
        intervalIntegral.integral_zero
  · have h₁ : 1 ≤ t := le_of_not_gt (fun he => ht ⟨h,he⟩)
    have eq : (∫ s in (1:ℝ)..t, b s) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le h₁]
      exact fun s hs => vanish s (fun hu => (not_lt_of_ge hs.1) hu.2)
    have h₀ := hb.zero
    unfold primitive at h₀ ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hb.smooth.continuous.intervalIntegrable 0 1)
      (hb.smooth.continuous.intervalIntegrable 1 t),h₀,eq,zero_add]

theorem Shape.primitive_le (hb : Shape b) (t : ℝ) : |primitive b t| ≤ mass b := by
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1.le).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2.le
        (Eventually.of_forall (fun _ => norm_nonneg _))
        (hb.smooth.continuous.norm.intervalIntegrable 0 1))
  · rw [hb.primitive_zero ht,abs_zero]
    exact mass_nonneg _

/-- A pulse slot with positive radius and arbitrary signed amplitude. -/
structure Slot where
  shape : ℝ → ℝ
  valid : Shape shape
  A : ℝ
  r : ℝ
  pos : 0 < r
  stop : ℝ

namespace Slot
variable (s : Slot)

def window : Set ℝ := Ioo (s.stop - s.r ^ 2) s.stop

def phase (t : ℝ) : ℝ := 1 + (t - s.stop) / s.r ^ 2

def signal (t : ℝ) : ℝ := s.A / s.r * s.shape (s.phase t)

def bound : ℝ := |s.A| * s.r * mass s.shape

theorem phase_mem (t : ℝ) : s.phase t ∈ Ioo (0:ℝ) 1 ↔ t ∈ s.window := by
  have hp := sq_pos_of_pos s.pos
  unfold window phase
  rw [mem_Ioo,mem_Ioo,add_comm 1,← neg_lt_iff_pos_add,add_lt_iff_neg_right,
    lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem smooth : ContDiff ℝ (⊤ : ℕ∞) s.signal :=
  contDiff_const.mul (s.valid.smooth.comp (contDiff_const.add
    ((contDiff_id.sub contDiff_const).div_const _)))

theorem support : tsupport s.signal ⊆ s.window := by
  intro t ht
  have hc : Continuous s.phase :=
    continuous_const.add ((continuous_id.sub continuous_const).div_const _)
  have h : t ∈ tsupport (s.shape ∘ s.phase) :=
    tsupport_mul_subset_right (f := fun _ => s.A / s.r) (g := s.shape ∘ s.phase) ht
  exact (s.phase_mem t).mp (s.valid.support (tsupport_comp_subset_preimage s.shape hc h))

theorem integral (x y : ℝ) :
    (∫ t in x..y, s.signal t) = s.A * s.r * (∫ u in s.phase x..s.phase y, s.shape u) := by
  unfold signal phase
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right
        (fun v : ℝ => s.shape (1+v/s.r^2)) s.stop,
      intervalIntegral.integral_comp_div (fun w : ℝ => s.shape (1+w))
        (pow_ne_zero 2 s.pos.ne'),
      intervalIntegral.integral_comp_add_left s.shape 1,smul_eq_mul]
  have := s.pos.ne'
  field_simp

theorem integral_zero : (∫ t in s.stop-s.r^2..s.stop, s.signal t) = 0 := by
  have hz : s.phase (s.stop-s.r^2) = 0 := by
    unfold phase
    rw [sub_right_comm,sub_self,zero_sub,neg_div,div_self (pow_ne_zero 2 s.pos.ne')]
    ring
  have ho : s.phase s.stop = 1 := by simp [phase]
  rw [s.integral,hz,ho,show (∫ t in (0:ℝ)..1, s.shape t) = 0 from s.valid.zero,mul_zero]

theorem primitive_eq (h : 0 ≤ s.stop-s.r^2) (t : ℝ) :
    primitive s.signal t = s.A * s.r * primitive s.shape (s.phase t) := by
  have hz := s.valid.primitive_zero (t := s.phase 0)
    (fun hx => (not_lt_of_ge h) ((s.phase_mem 0).mp hx).1)
  unfold primitive at hz ⊢
  rw [s.integral,← intervalIntegral.integral_add_adjacent_intervals
    (s.valid.smooth.continuous.intervalIntegrable 0 (s.phase 0))
    (s.valid.smooth.continuous.intervalIntegrable (s.phase 0) (s.phase t)), hz,zero_add]

theorem primitive_zero (h : 0 ≤ s.stop-s.r^2) {t : ℝ} (ht : t ∉ s.window) :
    primitive s.signal t = 0 := by
  rw [s.primitive_eq h,s.valid.primitive_zero (mt (s.phase_mem t).mp ht),mul_zero]

theorem primitive_le (h : 0 ≤ s.stop-s.r^2) (t : ℝ) :
    |primitive s.signal t| ≤ s.bound := by
  rw [s.primitive_eq h,abs_mul,abs_mul,abs_of_pos s.pos]
  exact mul_le_mul_of_nonneg_left (s.valid.primitive_le _) (mul_nonneg (abs_nonneg _) s.pos.le)

end Slot

variable {ι : Type*} [Fintype ι] {p : ι → Slot} {Δ T : ℝ}

def train (p : ι → Slot) (t : ℝ) : ℝ := ∑ i, (p i).signal t

/-- Only the *open* slots need to be disjoint. -/
structure Packed (T Δ : ℝ) (p : ι → Slot) : Prop where
  afterZero : ∀ i, 0 ≤ (p i).stop - (p i).r^2
  inside : ∀ i, (p i).window ⊆ Ioo (T-Δ) T
  separated : Pairwise (fun i j => Disjoint (p i).window (p j).window)

theorem Packed.control (hp : Packed T Δ p) : Control T Δ (train p) := by
  have hs : tsupport (train p) ⊆ ⋃ i, tsupport (p i).signal := by
    apply closure_minimal _ (isClosed_iUnion_of_finite (fun i => isClosed_tsupport _))
    intro t ht
    by_contra h
    apply ht
    apply Finset.sum_eq_zero
    intro i _
    by_contra he
    exact h (mem_iUnion.mpr ⟨i,subset_tsupport _ he⟩)
  have hw := hs.trans (iUnion_subset (fun i => (p i).support.trans (hp.inside i)))
  exact ⟨ContDiff.sum (fun i _ => (p i).smooth),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hw.trans Ioo_subset_Icc_self),hw⟩

theorem primitive_train (p : ι → Slot) (t : ℝ) :
    primitive (train p) t = ∑ i, primitive (p i).signal t :=
  intervalIntegral.integral_finsetSum
    (f := fun i => (p i).signal) (fun i _ => (p i).smooth.continuous.intervalIntegrable _ _)

theorem Packed.primitive_off (hp : Packed T Δ p) {t : ℝ} (ht : ∀ i, t ∉ (p i).window) :
    primitive (train p) t = 0 := by
  rw [primitive_train]
  exact Finset.sum_eq_zero fun i _ => (p i).primitive_zero (hp.afterZero i) (ht i)

theorem Packed.zero (hp : Packed T Δ p) : (∫ t in (0:ℝ)..T, train p t) = 0 :=
  hp.primitive_off (fun i h => lt_irrefl T (hp.inside i h).2)

/-- Contributions from earlier slots cancel exactly. -/
theorem Packed.bound (hp : Packed T Δ p) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, (p i).bound ≤ B) (t : ℝ) : |primitive (train p) t| ≤ B := by
  classical
  by_cases h : ∃ i, t ∈ (p i).window
  · obtain ⟨i,hi⟩ := h
    rw [primitive_train, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact ((p i).primitive_le (hp.afterZero i) t).trans (hb i)
    intro j _ hji
    exact (p j).primitive_zero (hp.afterZero j) (fun hj =>
      Set.disjoint_left.mp (hp.separated hji) hj hi)
  · rw [hp.primitive_off (not_exists.mp h),abs_zero]
    exact hB

/-- The uniform estimate allows the number of slots to diverge. -/
theorem uniform_primitive {κ : Type*} {l : Filter κ}
    {I : κ → Type*} [∀ n, Fintype (I n)] {s : ∀ n, I n → Slot}
    (hp : ∀ᶠ n in l, Packed T Δ (s n))
    {B : κ → ℝ} (hB : Tendsto B l (𝓝 0)) (hn : ∀ᶠ n in l, 0 ≤ B n)
    (hb : ∀ᶠ n in l, ∀ i, (s n i).bound ≤ B n) :
    TendstoUniformly (fun n => primitive (train (s n))) (fun _ => (0:ℝ)) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hp,hn,hb,hB.eventually (gt_mem_nhds hε)] with n hs h₁ h₂ h₃
  intro t
  rw [Real.dist_eq,zero_sub,abs_neg]
  exact (hs.bound h₁ h₂ t).trans_lt h₃

/-- Viscosity scaling preserves the primitive exactly. -/
theorem rescale_primitive {ν : ℝ} (hν : 0 < ν) (a : ℝ → ℝ) (t : ℝ) :
    primitive (fun s => ν * a (ν*s)) t = primitive a (ν*t) := by
  unfold primitive
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left a hν.ne',
    mul_zero, smul_eq_mul, mul_inv_cancel_left₀ hν.ne']

end SingleControl.Pulse
