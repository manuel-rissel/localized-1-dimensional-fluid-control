module

public import Boundary.PulseCycle
public import Boundary.TimedFlow

/-!
# The two-time evolution of the ideal pulses

At time t compose the three autonomous maps of each cycle in order,
with their running displacements. Every later cycle is still the
identity. The earlier cycles are stationary in time once the current
cycle starts. This gives the equation everywhere, including the joins.
Reversing the maps with negated displacements gives a smooth inverse.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial Filter
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}
namespace Pulse
variable (w : HarmonicLifts c)

abbrev firstFlow := w.first.extend w.mean.dom.bounded.closure
abbrev secondFlow := (w.first.second w.mean.meanStream).extend w.mean.dom.bounded.closure
local notation "P" => displacement Profiles.ρ

def reverseCycle (d θ : ℝ) (y : Plane) : Plane :=
  (firstFlow w).Φ (-(d * P θ)) ((secondFlow w).Φ (-(-(d/5) * P (θ-1))) ((firstFlow w).Φ (-(-(d/5) * P (θ-2))) y))

theorem reverse_cycle (d θ : ℝ) (y : Plane) :
    reverseCycle w d θ (cycle w d θ y) = y := by
  dsimp only [reverseCycle,cycle,firstFlow,secondFlow]
  rw [← (firstFlow w).group,neg_add_cancel,(firstFlow w).identity,← (secondFlow w).group,neg_add_cancel,(secondFlow w).identity,
    ← (firstFlow w).group,neg_add_cancel,(firstFlow w).identity]

theorem cycle_reverse (d θ : ℝ) (y : Plane) :
    cycle w d θ (reverseCycle w d θ y) = y := by
  dsimp only [reverseCycle,cycle,firstFlow,secondFlow]
  rw [← (firstFlow w).group,add_neg_cancel,(firstFlow w).identity,← (secondFlow w).group,add_neg_cancel,(secondFlow w).identity,
    ← (firstFlow w).group,add_neg_cancel,(firstFlow w).identity]

theorem cycle_zero (d : ℝ) {θ : ℝ} (hθ : θ ≤ 0) (y : Plane) :
    cycle w d θ y = y := by
  have h (z : ℝ) (hz : z ≤ 0) := displacement_left Profiles.ρ_support.subset hz
  simp only [cycle,h θ hθ,h (θ-1) (by linarith),h (θ-2) (by linarith),
    mul_zero,(firstFlow w).identity,(secondFlow w).identity]

theorem cycle_smooth (d : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => cycle w d p.1 p.2) := by
  have hp := displacement_smooth Profiles.ρ_smooth
  exact (firstFlow w).joint.comp ((contDiff_const.mul (hp.comp (contDiff_fst.sub contDiff_const))).prodMk
    ((secondFlow w).joint.comp ((contDiff_const.mul (hp.comp (contDiff_fst.sub contDiff_const))).prodMk
      ((firstFlow w).joint.comp ((contDiff_const.mul (hp.comp contDiff_fst)).prodMk contDiff_snd)))))

theorem reverse_smooth (d : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => reverseCycle w d p.1 p.2) := by
  have hp := displacement_smooth Profiles.ρ_smooth
  exact (firstFlow w).joint.comp ((contDiff_const.mul (hp.comp contDiff_fst)).neg.prodMk
    ((secondFlow w).joint.comp ((contDiff_const.mul (hp.comp (contDiff_fst.sub contDiff_const))).neg.prodMk
      ((firstFlow w).joint.comp ((contDiff_const.mul (hp.comp
        (contDiff_fst.sub contDiff_const))).neg.prodMk contDiff_snd)))))

def forward (S : ℝ) (n : ℕ) : ℕ → ℝ → Plane → Plane
  | 0 => fun _ y => y
  | k+1 => fun t y => cycle w (S/n) (cycleClock S S 1 n k t) (forward S n k t y)

def backward (S : ℝ) (n : ℕ) : ℕ → ℝ → Plane → Plane
  | 0 => fun _ y => y
  | k+1 => fun t y => backward S n k t (reverseCycle w (S/n) (cycleClock S S 1 n k t) y)

theorem forward_backward (S : ℝ) (n k : ℕ) (t : ℝ) (y : Plane) :
    forward w S n k t (backward w S n k t y) = y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => simp only [backward,forward,ih,cycle_reverse]

theorem backward_forward (S : ℝ) (n k : ℕ) (t : ℝ) (y : Plane) :
    backward w S n k t (forward w S n k t y) = y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => simp only [backward,forward,reverse_cycle,ih]

omit spatialPair in
private theorem clock_smooth (S : ℝ) (n k : ℕ) : ContDiff ℝ ∞ (cycleClock S S 1 n k) :=
  contDiff_const.mul (((contDiff_id.sub contDiff_const).div_const _).sub contDiff_const)

theorem forward_smooth (S : ℝ) (n k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => forward w S n k p.1 p.2) := by
  induction k with
  | zero => exact contDiff_snd
  | succ k ih =>
    exact (cycle_smooth w (S/n)).comp (((clock_smooth S n k).comp contDiff_fst).prodMk ih)

theorem backward_smooth (S : ℝ) (n k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => backward w S n k p.1 p.2) := by
  induction k with
  | zero => exact contDiff_snd
  | succ k ih =>
    exact ih.comp (contDiff_fst.prodMk ((reverse_smooth w (S/n)).comp
      (((clock_smooth S n k).comp contDiff_fst).prodMk contDiff_snd)))

omit spatialPair in
private theorem frozen_argument {F : ℝ → Plane → Plane} {u : ℝ → Plane} {v : Plane} {t : ℝ}
    (hF : ContDiff ℝ ∞ (fun p : ℝ × Plane => F p.1 p.2))
    (hu : HasDerivAt u 0 t) (hv : HasDerivAt (fun r => F r (u t)) v t) :
    HasDerivAt (fun r => F r (u r)) v t := by
  have hd := (hF.differentiable (by simp) (t,u t)).hasFDerivAt
  have hu' := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hu)
  have hv' := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (u t)))
  exact hu'.congr_deriv (hv'.unique hv)

private def field (θ : ℝ) (y : Plane) : Plane :=
  ((15 * Profiles.ρ θ - 3 * Profiles.ρ (θ-2))/4) • (firstFlow w).Z y -
    (3 * Profiles.ρ (θ-1)/4) • (secondFlow w).Z y

private theorem field_zero {θ : ℝ} (hθ : θ ≤ 0 ∨ 3 ≤ θ) (y : Plane) : field w θ y = 0 := by
  have h (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 2) : Profiles.ρ (θ-z) = 0 := by
    apply pulse_off
    rcases hθ with hθ | hθ
    · left; linarith
    · right; linarith
  have h0 : Profiles.ρ θ = 0 := by simpa using h 0 le_rfl (by norm_num)
  simp [field,h0,h 1 (by norm_num) (by norm_num),h 2 (by norm_num) le_rfl]

private def velocity (S : ℝ) (n k : ℕ) (t : ℝ) (y : Plane) : Plane :=
  ∑ j ∈ Finset.range k, field w (cycleClock S S 1 n j t) y

private theorem forward_deriv {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 0 < n)
    (k : ℕ) (t : ℝ) (y : Plane) :
    HasDerivAt (fun r => forward w S n k r y)
      (velocity w S n k t (forward w S n k t y)) t := by
  induction k with
  | zero => simpa [velocity,forward] using hasDerivAt_const t y
  | succ k ih =>
    have step (z : Plane) : velocity w S n (k+1) t z =
        velocity w S n k t z + field w (cycleClock S S 1 n k t) z :=
      Finset.sum_range_succ _ _
    rw [step]
    rcases lt_or_ge (cycleClock S S 1 n k t) 0 with ht | ht
    · simp only [field_zero w (.inl ht.le),add_zero,forward,cycle_zero w _ ht.le]
      apply ih.congr_of_eventuallyEq
      filter_upwards [(clock_smooth S n k).continuous.continuousAt.eventually (gt_mem_nhds ht)]
        with r hr
      exact cycle_zero w _ hr.le _
    have prior (z : Plane) : velocity w S n k t z = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply field_zero w
      right
      have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hj
      unfold cycleClock at ht ⊢
      linarith
    rw [prior] at ih
    rw [prior,zero_add]
    let F := fun r => cycle w (S/n) (cycleClock S S 1 n k r)
    have hF : ContDiff ℝ ∞ (fun p : ℝ × Plane => F p.1 p.2) :=
      (cycle_smooth w (S/n)).comp
        (((clock_smooth S n k).comp contDiff_fst).prodMk contDiff_snd)
    exact frozen_argument (F := F) (u := fun r => forward w S n k r y) hF ih (cycle_deriv w hS hn k t _)

theorem forward_curve {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 0 < n)
    (t : ℝ) (y : Plane) :
    HasDerivAt (fun r => vector (forward w S n n r y))
      (referenceVelocity w S n t (forward w S n n t y)) t := by
  refine (vectorEquiv.hasFDerivAt.comp_hasDerivAt t
    (forward_deriv w hS hn n t y)).congr_deriv ?_
  unfold velocity
  simp only [field,map_sub,map_smul,Finset.sum_sub_distrib,← Finset.sum_smul]
  rfl

end Pulse

def pulseFlow (w : HarmonicLifts c) (S : ℝ) (n : ℕ) (hS : 0 < S) (hn : 0 < n) :
    TimedFlow (referenceVelocity w S n) where
  move := fun s t y => Pulse.forward w S n n t (Pulse.backward w S n n s y)
  identity := Pulse.forward_backward w S n n
  group := by
    intro s t r y
    rw [Pulse.backward_forward]
  smooth := (Pulse.forward_smooth w S n n).comp
    ((contDiff_snd.comp contDiff_fst).prodMk
      ((Pulse.backward_smooth w S n n).comp
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))
  curve := fun s y t => Pulse.forward_curve w hS hn t _

end LocalizedBoundary
