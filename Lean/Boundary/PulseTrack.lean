module

public import Boundary.PulseFlow
public import Boundary.CycleTrack
public import Boundary.PullbackConstruction

/-!
# The reference motion follows the three switched arcs

In one cycle the earlier maps have reached their terminal displacements
and the later maps have not started. Removing these constant factors
exposes the three autonomous motions, including their common endpoints.
Area preservation follows by composition.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} (w : HarmonicLifts c)
namespace Pulse
local notation "P" => displacement Profiles.ρ

private theorem first_leg (d : ℝ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (x : Plane) :
    cycle w d r x = (firstFlow w).Φ (d * P r) (cycle w d 0 x) := by
  rw [cycle_zero w d le_rfl]
  have h (a : ℝ) (ha : a ≤ 0) := displacement_left Profiles.ρ_support.subset ha
  simp only [cycle,h (r-1) (by linarith [hr.2]),h (r-2) (by linarith [hr.2]),mul_zero,
    (firstFlow w).identity,(secondFlow w).identity]

private theorem second_leg (d : ℝ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (x : Plane) :
    cycle w d (1+r) x = (secondFlow w).Φ (-(d/5) * P r) (cycle w d 1 x) := by
  have hl (a : ℝ) (ha : a ≤ 0) := displacement_left Profiles.ρ_support.subset ha
  have hu (a : ℝ) (ha : 1 ≤ a) :=
    displacement_right Profiles.ρ_support.subset Profiles.ρ_mass ha
  simp only [cycle,hl (1+r-2) (by linarith [hr.2]),add_sub_cancel_left,
    hl (1-2) (by norm_num),hl (1-1) (by norm_num),hu (1+r) (by linarith [hr.1]),
    hu 1 le_rfl,mul_zero,(firstFlow w).identity,(secondFlow w).identity]

private theorem third_leg (d : ℝ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (x : Plane) :
    cycle w d (2+r) x = (firstFlow w).Φ (-(d/5) * P r) (cycle w d 2 x) := by
  have hu (a : ℝ) (ha : 1 ≤ a) :=
    displacement_right Profiles.ρ_support.subset Profiles.ρ_mass ha
  simp only [cycle,add_sub_cancel_left,
    displacement_left Profiles.ρ_support.subset (by norm_num : (2:ℝ)-2 ≤ 0),
    hu (2+r) (by linarith [hr.1]),hu (2+r-1) (by linarith [hr.1]),
    hu 2 (by norm_num),hu (2-1) (by norm_num),mul_zero,(firstFlow w).identity]

private theorem cycle_done (d : ℝ) {r : ℝ} (hr : 3 ≤ r) (x : Plane) :
    cycle w d r x = cycle w d 3 x := by
  have hu (a : ℝ) (ha : 1 ≤ a) :=
    displacement_right Profiles.ρ_support.subset Profiles.ρ_mass ha
  simp only [cycle,hu r (by linarith),hu (r-1) (by linarith),hu (r-2) (by linarith),
    hu 3 (by norm_num),hu (3-1) (by norm_num),hu (3-2) (by norm_num)]

variable {S : ℝ} {n : ℕ}

private theorem previous (hS : 0 < S) (hn : 0 < n) (j k : ℕ) (hk : k ≤ j)
    {r : ℝ} (hr : 0 ≤ r) (x : Plane) :
    forward w S n k (cycleTime S S 1 n j r) x =
      forward w S n k (cycleTime S S 1 n j 0) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd (z : ℝ) (hz : 0 ≤ z) :
        3 ≤ cycleClock S S 1 n k (cycleTime S S 1 n j z) := by
      have hc := cycleClock_time hS one_pos hn S j z
      have hkj : (k:ℝ) + 1 ≤ j := by exact_mod_cast hk
      unfold cycleClock at hc ⊢
      linarith
    simp only [forward,cycle_done w _ (hd r hr),cycle_done w _ (hd 0 le_rfl),
      ih (Nat.le_of_succ_le hk)]

theorem forward_cycle (hS : 0 < S) (hn : 0 < n) {j k : ℕ} (hj : j < k)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 3) (x : Plane) :
    forward w S n k (cycleTime S S 1 n j r) x =
      cycle w (S/n) r (forward w S n j (cycleTime S S 1 n j 0) x) := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ k ih =>
    have hc := cycleClock_time hS one_pos hn S j r
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hjk
    · simp only [forward,hc,previous w hS hn j j le_rfl hr.1]
    have hz : cycleClock S S 1 n k (cycleTime S S 1 n j r) ≤ 0 := by
      have hk : (j:ℝ) + 1 ≤ k := by exact_mod_cast hjk
      unfold cycleClock at hc ⊢
      linarith [hr.2]
    simp only [forward,cycle_zero w _ hz,ih hjk]

omit spatialPair in
private theorem area {ψ : Plane → ℝ} (g : Extension.Flow (closure Ω) ψ) (t : ℝ) :
    MeasurePreserving (g.Φ t) :=
  (Switched.generator g le_rfl).area t

theorem forward_area (S : ℝ) (n k : ℕ) (t : ℝ) :
    MeasurePreserving (forward w S n k t) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    exact (area (firstFlow w) _).comp ((area (secondFlow w) _).comp
      ((area (firstFlow w) _).comp ih))

theorem backward_area (S : ℝ) (n k : ℕ) (t : ℝ) :
    MeasurePreserving (backward w S n k t) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    exact ih.comp ((area (firstFlow w) _).comp
      ((area (secondFlow w) _).comp (area (firstFlow w) _)))

end Pulse

open Pulse

theorem pulse_track {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 0 < n) (s : ℝ) (x : Plane) :
    Switched.AllCycles (w.switched (w.pullbacks S)).fields.system.motion S n
      (fun t => (pulseFlow w S n hS hn).move s t x) := by
  intro j hj
  let y := backward w S n n s x
  let z := forward w S n j (cycleTime S S 1 n j 0) y
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 3) :
      (pulseFlow w S n hS hn).move s (cycleTime S S 1 n j r) x = cycle w (S/n) r z :=
    forward_cycle w hS hn hj hr y
  constructor
  · intro r hr
    dsimp only
    rw [he r ⟨hr.1,by linarith [hr.2]⟩,he 0 (by constructor <;> norm_num)]
    exact first_leg w _ hr _
  · intro r hr
    dsimp only
    rw [he (1+r) (by constructor <;> linarith [hr.1,hr.2]),he 1 (by constructor <;> norm_num)]
    exact second_leg w _ hr _
  · intro r hr
    dsimp only
    rw [he (2+r) (by constructor <;> linarith [hr.1,hr.2]),he 2 (by constructor <;> norm_num)]
    exact third_leg w _ hr _

theorem pulse_area {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 0 < n) (s t : ℝ) :
    MeasurePreserving ((pulseFlow w S n hS hn).move s t) :=
  (forward_area w S n n t).comp (backward_area w S n n s)

theorem referenceVelocity_smooth (S : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => referenceVelocity w S n p.1 p.2) :=
  (((leading_smooth S n).comp contDiff_fst).smul
    (vectorEquiv.contDiff.comp ((firstFlow w).smooth.comp contDiff_snd))).sub
    (((outgoing_smooth S n).comp contDiff_fst).smul
      (vectorEquiv.contDiff.comp ((secondFlow w).smooth.comp contDiff_snd)))

end LocalizedBoundary
