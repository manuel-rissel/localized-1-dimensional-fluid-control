module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Primitive
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two smooth signals in physical time

The clock in a cycle runs from 0 to 3. Each third is a translated copy
of the unit interval. All three formulas are valid on closed intervals,
including their common endpoints. The underlying smooth functions on ℝ
are added, so that there is no differentiability assumption at a join.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory

/-- Physical time at normalized position z in the j-th cycle. -/
def cycleTime (S b δ : ℝ) (n j : ℕ) (z : ℝ) : ℝ :=
  b - δ*S + δ*(S/n)*(j + z/3)

/-- The clock takes values in [0,3] during the j-th cycle. -/
def cycleClock (S b δ : ℝ) (n j : ℕ) (t : ℝ) : ℝ :=
  3 * ((t - (b - δ*S)) / (δ*(S/n)) - j)

/-- Smooth realization of the schedule on the entire physical interval. -/
structure IsSchedule (ρ : ℝ → ℝ) (a : ℝ × ℝ → ℝ) (S b δ : ℝ) (n : ℕ)
    (α β : ℝ → ℝ) : Prop where
  cycles_pos : 0 < n
  smooth_left : ContDiff ℝ (⊤ : ℕ∞) α
  smooth_right : ContDiff ℝ (⊤ : ℕ∞) β
  compact_left : HasCompactSupport α
  compact_right : HasCompactSupport β
  support_left : tsupport α ⊆ Icc (b - δ*S) b
  support_right : tsupport β ⊆ Icc (b - δ*S) b
  inflow : ∀ j : ℕ, j < n → ∀ θ ∈ Icc (0:ℝ) 1,
    α (cycleTime S b δ n j θ) = 15 * ρ θ / (4*δ) ∧
    β (cycleTime S b δ n j θ) = a (j*(S/n),displacement ρ θ)
  reversal : ∀ j : ℕ, j < n → ∀ θ ∈ Icc (0:ℝ) 1,
    α (cycleTime S b δ n j (1+θ)) = 0 ∧
    β (cycleTime S b δ n j (1+θ)) = -3 * ρ θ / (4*δ)
  outflow : ∀ j : ℕ, j < n → ∀ θ ∈ Icc (0:ℝ) 1,
    α (cycleTime S b δ n j (2+θ)) = -3 * ρ θ / (4*δ) ∧
    β (cycleTime S b δ n j (2+θ)) = 0

variable {ρ α β : ℝ → ℝ} {a : ℝ × ℝ → ℝ} {S b δ T σ : ℝ} {n j : ℕ}

theorem IsSchedule.window (h : IsSchedule ρ a S b δ n α β)
    (h₁ : T - σ < b - δ * S) (h₂ : b < T) :
    tsupport α ⊆ Ioo (T-σ) T ∧ tsupport β ⊆ Ioo (T-σ) T := by
  have hsub : Icc (b - δ*S) b ⊆ Ioo (T-σ) T :=
    fun _ hx => ⟨h₁.trans_le hx.1, hx.2.trans_lt h₂⟩
  exact ⟨h.support_left.trans hsub, h.support_right.trans hsub⟩

theorem cycleClock_time (hS : 0 < S) (hδ : 0 < δ) (hn : 0 < n)
    (b : ℝ) (j : ℕ) (z : ℝ) :
    cycleClock S b δ n j (cycleTime S b δ n j z) = z := by
  have hc : 0 < δ*(S/n) := mul_pos hδ (div_pos hS (Nat.cast_pos.mpr hn))
  unfold cycleClock cycleTime
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc.ne']
  ring

theorem cycleTime_clock (hS : 0 < S) (hδ : 0 < δ) (hn : 0 < n)
    (b : ℝ) (j : ℕ) (t : ℝ) :
    cycleTime S b δ n j (cycleClock S b δ n j t) = t := by
  have hc : 0 < δ*(S/n) := mul_pos hδ (div_pos hS (Nat.cast_pos.mpr hn))
  unfold cycleTime cycleClock
  rw [mul_div_cancel_left₀ _ (show (3:ℝ) ≠ 0 by norm_num), add_sub_cancel,
    mul_div_cancel₀ _ hc.ne']
  ring

theorem cycleTime_mem (hS : 0 < S) (hδ : 0 < δ) (b : ℝ) (hj : j < n)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 3) :
    cycleTime S b δ n j z ∈ Icc (b - δ*S) b := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hc : 0 < δ*(S/n) := mul_pos hδ (div_pos hS hn)
  have hu : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hl : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have he : δ * (S/n) * n = δ * S := by rw [mul_assoc, div_mul_cancel₀ _ hn.ne']
  unfold cycleTime
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hc.le (by linarith [hz.1]))
  · have hle : (j:ℝ) + z/3 ≤ n := by linarith [hz.2]
    linarith [mul_le_mul_of_nonneg_left hle hc.le]

/-- Sum the extensions by zero of the smooth functions on the individual cycles. -/
def stitch (S b δ : ℝ) (n : ℕ) (P : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, P j (cycleClock S b δ n j t)

theorem stitch_smooth (S b δ : ℝ) (n : ℕ) {P : ℕ → ℝ → ℝ}
    (hp : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (P j)) :
    ContDiff ℝ (⊤ : ℕ∞) (stitch S b δ n P) := by
  apply ContDiff.sum
  intro j _
  exact (hp j).comp (contDiff_const.mul
    (((contDiff_id.sub contDiff_const).div_const _).sub contDiff_const))

theorem stitch_support (hS : 0 < S) (hδ : 0 < δ) (b : ℝ) (n : ℕ) {P : ℕ → ℝ → ℝ}
    (hp : ∀ j, Function.support (P j) ⊆ Ioo 0 3) :
    tsupport (stitch S b δ n P) ⊆ Icc (b - δ*S) b := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra he
  apply ht
  apply Finset.sum_eq_zero
  intro i hi
  have hlt := Finset.mem_range.mp hi
  by_contra hu
  have hmem := cycleTime_mem hS hδ b hlt (Ioo_subset_Icc_self (hp i hu))
  rw [cycleTime_clock hS hδ (Nat.zero_lt_of_lt hlt)] at hmem
  exact he hmem

theorem stitch_cycle (hS : 0 < S) (hδ : 0 < δ) (b : ℝ) {P : ℕ → ℝ → ℝ}
    (hp : ∀ j, Function.support (P j) ⊆ Ioo 0 3) (hj : j < n)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 3) :
    stitch S b δ n P (cycleTime S b δ n j z) = P j z := by
  have hclock := cycleClock_time hS hδ (Nat.zero_lt_of_lt hj) b j z
  unfold stitch
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [hclock]
  intro i _ hij
  by_contra hu
  rcases hp i hu with ⟨hi,hj'⟩
  unfold cycleClock at hclock hi hj'
  rcases lt_or_gt_of_ne hij with h|h
  · have h' : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [hz.1]
  · have h' : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [hz.2]

/-- The two elementary pulse shapes, both extended by zero to the whole real line. -/
def alphaCycle (ρ : ℝ → ℝ) (δ : ℝ) (_j : ℕ) (z : ℝ) : ℝ :=
  15 * ρ z / (4*δ) - 3 * ρ (z-2) / (4*δ)

def betaCycle (ρ : ℝ → ℝ) (a : ℝ × ℝ → ℝ) (S δ : ℝ) (n j : ℕ) (z : ℝ) : ℝ :=
  a (j*(S/n), displacement ρ z) - 3 * ρ (z-1) / (4*δ)

private theorem vanish_outside {u : ℝ → ℝ} (hu : Function.support u ⊆ Ioo 0 1)
    {z : ℝ} (hz : z ≤ 0 ∨ 1 ≤ z) : u z = 0 := by
  by_contra h
  rcases hu h with ⟨hl,hr⟩
  exact hz.elim (not_le_of_gt hl) (not_le_of_gt hr)

private theorem alphaCycle_support (hρs : Function.support ρ ⊆ Ioo 0 1)
    (δ : ℝ) (j : ℕ) : Function.support (alphaCycle ρ δ j) ⊆ Ioo 0 3 := by
  intro z hz
  by_contra h
  apply hz
  have he : z ≤ 0 ∨ 3 ≤ z := by simpa only [mem_Ioo,not_and_or,not_lt] using h
  have h₁ : z ≤ 0 ∨ 1 ≤ z := by rcases he with he|he <;> [left; right] <;> linarith
  have h₂ : z-2 ≤ 0 ∨ 1 ≤ z-2 := by rcases he with he|he <;> [left; right] <;> linarith
  simp only [alphaCycle, vanish_outside hρs h₁, vanish_outside hρs h₂, mul_zero, zero_div,
    sub_zero]

private theorem betaCycle_support (hρs : Function.support ρ ⊆ Ioo 0 1)
    (ha : ∀ s : ℝ, Function.support (fun z => a (s,displacement ρ z)) ⊆ Ioo 0 1)
    (S δ : ℝ) (n j : ℕ) : Function.support (betaCycle ρ a S δ n j) ⊆ Ioo 0 3 := by
  intro z hz
  by_contra h
  apply hz
  have he : z ≤ 0 ∨ 3 ≤ z := by simpa only [mem_Ioo,not_and_or,not_lt] using h
  have h₁ : z ≤ 0 ∨ 1 ≤ z := by rcases he with he|he <;> [left; right] <;> linarith
  have h₂ : z-1 ≤ 0 ∨ 1 ≤ z-1 := by rcases he with he|he <;> [left; right] <;> linarith
  unfold betaCycle
  rw [vanish_outside (ha (j*(S/n))) h₁, vanish_outside hρs h₂, mul_zero, zero_div, sub_zero]

theorem stitch_isSchedule (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρs : Function.support ρ ⊆ Ioo 0 1) (hρn : (∫ t, ρ t) = 1)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (has : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (hS : 0 < S) (hδ : 0 < δ) (hn : 0 < n) (b : ℝ) :
    IsSchedule ρ a S b δ n (stitch S b δ n (alphaCycle ρ δ))
      (stitch S b δ n (betaCycle ρ a S δ n)) := by
  have hm : ∀ s : ℝ, Function.support (fun z => a (s,displacement ρ z)) ⊆ Ioo 0 1 :=
    fun s => (subset_tsupport _).trans (inflow_support hρ hρs hρn has s)
  have hα := alphaCycle_support hρs δ
  have hβ := betaCycle_support hρs hm S δ n
  have hs₁ := stitch_support hS hδ b n hα
  have hs₂ := stitch_support hS hδ b n hβ
  refine ⟨hn, ?_, ?_, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs₁,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs₂, hs₁, hs₂, ?_, ?_, ?_⟩
  · apply stitch_smooth
    intro j
    exact ((contDiff_const.mul hρ).div_const _).sub
      ((contDiff_const.mul (hρ.comp (contDiff_id.sub contDiff_const))).div_const _)
  · apply stitch_smooth
    intro j
    exact (ha.comp (contDiff_const.prodMk (displacement_smooth hρ))).sub
      ((contDiff_const.mul (hρ.comp (contDiff_id.sub contDiff_const))).div_const _)
  · rintro j hj θ ⟨hl,hr⟩
    have hz : θ ∈ Icc (0:ℝ) 3 := ⟨hl,by linarith⟩
    rw [stitch_cycle hS hδ b hα hj hz,stitch_cycle hS hδ b hβ hj hz]
    have h₁ : ρ (θ-1) = 0 := vanish_outside hρs (.inl (by linarith))
    have h₂ : ρ (θ-2) = 0 := vanish_outside hρs (.inl (by linarith))
    simp [alphaCycle,betaCycle,h₁,h₂]
  · rintro j hj θ ⟨hl,hr⟩
    have hz : 1+θ ∈ Icc (0:ℝ) 3 := by constructor <;> linarith
    rw [stitch_cycle hS hδ b hα hj hz,stitch_cycle hS hδ b hβ hj hz]
    have h₀ : ρ (1+θ) = 0 := vanish_outside hρs (.inr (by linarith))
    have h₂ : ρ (1+θ-2) = 0 := vanish_outside hρs (.inl (by linarith))
    have he : a (j*(S/n), displacement ρ (1+θ)) = 0 :=
      vanish_outside (hm _) (.inr (by linarith))
    simp [alphaCycle,betaCycle,h₀,h₂,he,neg_div]
  · rintro j hj θ ⟨hl,hr⟩
    have hz : 2+θ ∈ Icc (0:ℝ) 3 := by constructor <;> linarith
    rw [stitch_cycle hS hδ b hα hj hz,stitch_cycle hS hδ b hβ hj hz]
    have h₀ : ρ (2+θ) = 0 := vanish_outside hρs (.inr (by linarith))
    have h₁ : ρ (2+θ-1) = 0 := vanish_outside hρs (.inr (by linarith))
    have he : a (j*(S/n), displacement ρ (2+θ)) = 0 :=
      vanish_outside (hm _) (.inr (by linarith))
    simp [alphaCycle,betaCycle,h₀,h₁,he,neg_div]

theorem schedule_exists (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρs : Function.support ρ ⊆ Ioo 0 1) (hρn : (∫ t, ρ t) = 1)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (has : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (hS : 0 < S) (hδ : 0 < δ) (hn : 0 < n) (b : ℝ) :
    ∃ α β : ℝ → ℝ, IsSchedule ρ a S b δ n α β :=
  ⟨_, _, stitch_isSchedule hρ hρs hρn ha has hS hδ hn b⟩

/-- One common first signal works for a parameter family. The second signal is jointly
continuous in the parameter and physical time. -/
theorem schedule_family {Q : Type*} [TopologicalSpace Q] {A : Q → ℝ × ℝ → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρs : Function.support ρ ⊆ Ioo 0 1) (hρn : (∫ t, ρ t) = 1)
    (hA : ∀ q, ContDiff ℝ (⊤ : ℕ∞) (A q))
    (hAs : ∀ q, tsupport (A q) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (hAc : Continuous (fun p : Q × (ℝ × ℝ) => A p.1 p.2))
    (hS : 0 < S) (hδ : 0 < δ) (hn : 0 < n) (b : ℝ) :
    ∃ α : ℝ → ℝ, ∃ β : Q → ℝ → ℝ, (∀ q, IsSchedule ρ (A q) S b δ n α (β q)) ∧
      Continuous (fun p : Q × ℝ => β p.1 p.2) := by
  refine ⟨stitch S b δ n (alphaCycle ρ δ),
    fun q => stitch S b δ n (betaCycle ρ (A q) S δ n),
    fun q => stitch_isSchedule hρ hρs hρn (hA q) (hAs q) hS hδ hn b, ?_⟩
  unfold stitch
  apply continuous_finsetSum
  intro j _
  have hc : Continuous (fun p : Q × ℝ => cycleClock S b δ n j p.2) :=
    continuous_const.mul (((continuous_snd.sub continuous_const).div_const _).sub continuous_const)
  exact (hAc.comp (continuous_fst.prodMk
    (continuous_const.prodMk ((displacement_smooth hρ).continuous.comp hc)))).sub
      ((continuous_const.mul (hρ.continuous.comp (hc.sub continuous_const))).div_const _)

/-- Integrating on a part of a physical pulse introduces the factor δℓ/3. -/
theorem cycleTime_integral {u p : ℝ → ℝ} {r θ : ℝ}
    (hu : Continuous u) (hθ : 0 ≤ θ)
    (hp : ∀ x ∈ Icc (0 : ℝ) θ, u (cycleTime S b δ n j (r+x)) = p x) :
    (∫ t in (cycleTime S b δ n j r)..(cycleTime S b δ n j (r+θ)), u t) =
      (∫ x in (0:ℝ)..θ, p x) * (δ*(S/n)/3) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun z => cycleTime S b δ n j (r+z)) (δ*(S/n)/3) x := by
    intro x
    rw [show δ*(S/n)/3 = δ*(S/n)*(1/3) by ring]
    exact (((((hasDerivAt_id' x).const_add r).div_const 3).const_add (j:ℝ)).const_mul
      (δ*(S/n))).const_add (b-δ*S)
  have h := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := θ)
    (fun x _ => hd x) continuousOn_const hu
  simp only [Function.comp_apply, add_zero] at h
  rw [← h, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hθ] at hx
  dsimp
  rw [hp x hx]

private theorem cycleTime_mass {u : ℝ → ℝ} {r c : ℝ} (hu : Continuous u)
    (hρs : Function.support ρ ⊆ Ioo 0 1) (hρn : (∫ t, ρ t) = 1)
    (hδ : 0 < δ)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, u (cycleTime S b δ n j (r+x)) = c*ρ x / (4*δ)) :
    (∫ t in (cycleTime S b δ n j r)..(cycleTime S b δ n j (r+1)), u t) =
      (c/12)*(S/n) := by
  have hi : (∫ x in (0:ℝ)..1, ρ x) = 1 :=
    (intervalIntegral.integral_eq_integral_of_support_subset
      (fun _ hx => ⟨(hρs hx).1,(hρs hx).2.le⟩)).trans hρn
  rw [cycleTime_integral (p := fun x => c*ρ x / (4*δ)) hu zero_le_one hp,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul, hi]
  field_simp
  ring

/-- The physical displacements of the three large pulses are independent of compression.
Their coefficients give the slow drift X − Y/4. -/
theorem IsSchedule.displacements (h : IsSchedule ρ a S b δ n α β)
    (hρs : Function.support ρ ⊆ Ioo 0 1) (hρn : (∫ t, ρ t) = 1)
    (hδ : 0 < δ) (hj : j < n) :
    (∫ t in (cycleTime S b δ n j 0)..(cycleTime S b δ n j 1), α t) = (5/4)*(S/n) ∧
    (∫ t in (cycleTime S b δ n j 1)..(cycleTime S b δ n j 2), β t) = -(1/4)*(S/n) ∧
    (∫ t in (cycleTime S b δ n j 2)..(cycleTime S b δ n j 3), α t) = -(1/4)*(S/n) := by
  refine ⟨?_,?_,?_⟩
  · have he := cycleTime_mass (S := S) (b := b) (n := n) (j := j) (r := 0) (c := 15)
      h.smooth_left.continuous hρs hρn hδ
      (fun x hx => by rw [zero_add]; exact (h.inflow j hj x hx).1)
    norm_num at he ⊢
    exact he
  · have he := cycleTime_mass (S := S) (b := b) (n := n) (j := j) (r := 1) (c := -3)
      h.smooth_right.continuous hρs hρn hδ (fun x hx => (h.reversal j hj x hx).2)
    norm_num at he ⊢
    exact he
  · have he := cycleTime_mass (S := S) (b := b) (n := n) (j := j) (r := 2) (c := -3)
      h.smooth_left.continuous hρs hρn hδ (fun x hx => (h.outflow j hj x hx).1)
    norm_num at he ⊢
    exact he

/-- At the threshold time, the primitive weighted by the physical inflow rate
is exactly the source term of one cell. This holds for every compression. -/
theorem IsSchedule.physical_primitive {f : ℝ → ℝ} {B : ℝ × ℝ → ℝ}
    (h : IsSchedule ρ (pulseSignal f B) S b δ n α β)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρs : Function.support ρ ⊆ Ioo 0 1) (hρn : (∫ t, ρ t) = 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hs : tsupport B ⊆ Ioo 0 S ×ˢ Ioo 1 2)
    (hδ : 0 < δ) (hj : j < n) {y : ℝ} (hy : y ∈ Ioo (1 : ℝ) 2) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, displacement ρ θ = inletThreshold y ∧
      f y ^ 2 * (∫ t in (cycleTime S b δ n j 0)..(cycleTime S b δ n j θ), α t * β t) =
        (S/n) * (inletThreshold y * f y * B (j*(S/n),y)) := by
  obtain ⟨θ,hθ,he,hi⟩ :=
    timed_pulse_identity hρ hρs hρn hf hp hB hs (j*(S/n)) hy
  refine ⟨θ,hθ,he,?_⟩
  let p := fun x => pulseSignal f B (j*(S/n),displacement ρ x) * (5/4 * ρ x)
  have hu : ∀ x ∈ Icc (0:ℝ) θ,
      α (cycleTime S b δ n j (0+x)) * β (cycleTime S b δ n j (0+x)) = (3/δ) * p x := by
    intro x hx
    obtain ⟨hα,hβ⟩ := h.inflow j hj x ⟨hx.1,hx.2.trans hθ.2.le⟩
    rw [zero_add,hα,hβ]
    unfold p
    ring
  have hh := cycleTime_integral (u := fun t => α t * β t) (p := fun x => (3/δ)*p x)
    (h.smooth_left.continuous.mul h.smooth_right.continuous) hθ.1.le hu
  rw [zero_add, intervalIntegral.integral_const_mul] at hh
  rw [hh, ← hi]
  change f y ^ 2 * (3/δ * (∫ x in (0:ℝ)..θ, p x) * (δ*(S/n)/3)) =
    (S/n) * (f y ^ 2 * (∫ x in (0:ℝ)..θ, p x))
  field_simp

section AffineFamily
variable {f : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The primitive and its displacement derivative respect affine dependence
on a parameter, including a nonzero base point. -/
theorem pulseSignal_family_affine (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (B : E →ᵃ[ℝ] (ℝ × ℝ → ℝ))
    (hB : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (B p))
    (hs : ∀ p, tsupport (B p) ⊆ Ioo 0 S ×ˢ Ioo 1 2) :
    ∃ U : E →ᵃ[ℝ] (ℝ × ℝ → ℝ), ∀ p, U p = pulseSignal f (B p) := by
  let U := fun p => pulseSignal f (B p)
  have ha (x y : E) (c : ℝ) : U (x+c • y) = U x + c • (U y - U 0) := by
    have hq : pulsePrimitive f (B (x+c • y)) = fun t =>
        pulsePrimitive f (B x) t + c * (pulsePrimitive f (B y) t - pulsePrimitive f (B 0) t) := by
      funext t
      rw [congrFun B.decomp (x+c • y), congrFun B.decomp x, congrFun B.decomp y]
      simp only [pulsePrimitive, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    funext t
    have hd (p : E) := (pulsePrimitive_smooth hf hp (hB p) (hs p)).differentiable (by simp) t
    have hds : DifferentiableAt ℝ
        (fun z => pulsePrimitive f (B y) z - pulsePrimitive f (B 0) z) t :=
      (hd y).sub (hd 0)
    simp only [U, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pulseSignal, hq]
    rw [fderiv_fun_add (hd x) (hds.const_mul c),
      fderiv_const_mul hds c, fderiv_fun_sub (hd y) (hd 0)]
    simp
  let L : E →ₗ[ℝ] (ℝ × ℝ → ℝ) := {
    toFun := fun p => U p - U 0
    map_add' := by
      intro x y
      have he := ha x y 1
      rw [one_smul,one_smul] at he
      rw [he]
      abel
    map_smul' := by
      intro c y
      have he := ha 0 y c
      rw [zero_add] at he
      simp [he]
  }
  exact ⟨AffineMap.mk' U L 0 (fun p => by simp [L, vsub_eq_sub, vadd_eq_add]), fun _ => rfl⟩

/-- Finite-dimensionality makes the affinely encoded family jointly smooth
without requiring any topology on the space of smooth inflow functions. -/
theorem pulseSignal_joint_smooth [FiniteDimensional ℝ E] (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (B : E →ᵃ[ℝ] (ℝ × ℝ → ℝ))
    (hB : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (B p))
    (hs : ∀ p, tsupport (B p) ⊆ Ioo 0 S ×ˢ Ioo 1 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : E × (ℝ × ℝ) => pulseSignal f (B p.1) p.2) := by
  obtain ⟨U,hU⟩ := pulseSignal_family_affine hf hp B hB hs
  let b := Module.finBasis ℝ E
  have hc (q : E) : ContDiff ℝ (⊤ : ℕ∞) (U q) := by
    rw [hU]
    exact pulseSignal_smooth hf hp (hB q) (hs q)
  have he (p : E × (ℝ × ℝ)) : pulseSignal f (B p.1) p.2 =
      (∑ i, b.coord i p.1 * (U (b i) p.2 - U 0 p.2)) + U 0 p.2 := by
    have hd (i : Fin (Module.finrank ℝ E)) :
        U.linear (b i) = U (b i) - U 0 := by
      simpa only [vsub_eq_sub, sub_zero] using U.linearMap_vsub (b i) 0
    have hy := congrArg U.linear (b.sum_repr p.1)
    rw [map_sum] at hy
    simp only [map_smul, hd] at hy
    rw [← hU, congrFun U.decomp p.1]
    change (U.linear p.1 + U 0) p.2 = _
    rw [← hy]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Module.Basis.coord_apply]
  simp_rw [he]
  refine ContDiff.add ?_ ((hc 0).comp contDiff_snd)
  apply ContDiff.sum
  intro i _
  let c : E →L[ℝ] ℝ := ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  exact (c.contDiff.comp contDiff_fst).mul (((hc (b i)).sub (hc 0)).comp contDiff_snd)

theorem pulseSignal_joint [FiniteDimensional ℝ E] (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < f y)
    (B : E →ᵃ[ℝ] (ℝ × ℝ → ℝ))
    (hB : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (B p))
    (hs : ∀ p, tsupport (B p) ⊆ Ioo 0 S ×ˢ Ioo 1 2) :
    Continuous (fun p : E × (ℝ × ℝ) => pulseSignal f (B p.1) p.2) :=
  (pulseSignal_joint_smooth hf hp B hB hs).continuous

/-- Jointly smooth data give joint smoothness of the physical signal, including
time derivatives, on all of parameter space times the real line. -/
theorem schedule_smooth_family {A : E → ℝ × ℝ → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρs : Function.support ρ ⊆ Ioo 0 1) (hρn : (∫ t, ρ t) = 1)
    (hA : ∀ q, ContDiff ℝ (⊤ : ℕ∞) (A q))
    (hAs : ∀ q, tsupport (A q) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (hAc : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × (ℝ × ℝ) => A p.1 p.2))
    (hS : 0 < S) (hδ : 0 < δ) (hn : 0 < n) (b : ℝ) :
    ∃ α : ℝ → ℝ, ∃ β : E → ℝ → ℝ, (∀ q, IsSchedule ρ (A q) S b δ n α (β q)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ => β p.1 p.2) := by
  refine ⟨stitch S b δ n (alphaCycle ρ δ),
    fun q => stitch S b δ n (betaCycle ρ (A q) S δ n),
    fun q => stitch_isSchedule hρ hρs hρn (hA q) (hAs q) hS hδ hn b, ?_⟩
  unfold stitch
  apply ContDiff.sum
  intro j _
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ => cycleClock S b δ n j p.2) :=
    contDiff_const.mul (((contDiff_snd.sub contDiff_const).div_const _).sub contDiff_const)
  exact (hAc.comp (contDiff_fst.prodMk
    (contDiff_const.prodMk ((displacement_smooth hρ).comp hc)))).sub
      ((contDiff_const.mul (hρ.comp (hc.sub contDiff_const))).div_const _)

end AffineFamily

end LocalizedBoundary
