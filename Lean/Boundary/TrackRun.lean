module

public import Boundary.CycleTrack
public import Boundary.TrackStep
public import Boundary.SwitchedIteration

/-!
# Reading the scalar along an entire switched trajectory

After the last contact, every full cycle preserves the transported
value. Thus the value at the final time is determined either by the
initial point or by the single cycle in which the last contact occurs.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary.Switched
open Set Spatial

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {X Y : Plane → Plane}
    {A S : ℝ} {n : ℕ} {p : Pair X Y A} {γ : ℝ → Plane}

omit spatialPair in
private theorem cycle_start (S : ℝ) (n j : ℕ) :
    cycleTime S S 1 n j 0 = j * (S/n) := by
  simp [cycleTime,mul_comm]

omit spatialPair in
private theorem cycle_end (S : ℝ) (n j : ℕ) :
    cycleTime S S 1 n j 3 = ((j+1 : ℕ) : ℝ) * (S/n) := by
  simp [cycleTime,mul_comm]

omit spatialPair in
private theorem cycle_mono (hd : 0 < S/n) (j : ℕ) :
    StrictMono (cycleTime S S 1 n j) := by
  intro u v huv
  unfold cycleTime
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (add_lt_add_right (div_lt_div_of_pos_right huv (by norm_num)) _) (mul_pos one_pos hd)) _

omit spatialPair in
private theorem all_time (hd : 0 < S/n) (hn : 0 < n) : 0 < S := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  simpa only [div_mul_cancel₀ _ hp.ne'] using mul_pos hd hp

omit spatialPair in
private theorem cycle_bound (hS : 0 < S) {j : ℕ} (hj : j < n) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 3) : cycleTime S S 1 n j r ≤ S :=
  (cycleTime_mem hS one_pos S hj hr).2

/-- Carry the value at the beginning of cycle k through all later cycles. -/
private theorem AllCycles.retain (h : AllCycles p S n γ) (ho : IsOpen Ω)
    (hd : 0 < S/n) (hj : p.Jacobian c (S/n)) (hn : 0 < n)
    {k : ℕ} (hk : k ≤ n) (inside : ∀ s ∈ Icc (k*(S/n)) S, γ s ∈ Ω)
    (a : Plane → ℝ) (q : Vorticity Ω) :
    (p.stage ho hd hj).run c (S/n) q a n (γ S) =
      (p.stage ho hd hj).run c (S/n) q a k (γ (k*(S/n))) := by
  let R := (p.stage ho hd hj).run c (S/n) q a
  have hs (j : ℕ) (hkj : k ≤ j) (hjn : j < n) :
      R (j+1) (γ ((j+1 : ℕ)*(S/n))) = R j (γ (j*(S/n))) := by
    have hi (r : ℝ) (hr : r ∈ Icc (0:ℝ) 3) : γ (cycleTime S S 1 n j r) ∈ Ω := by
      apply inside
      refine ⟨?_,cycle_bound (all_time hd hn) hjn hr⟩
      calc
        _ ≤ (j:ℝ) * (S/n) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkj) hd.le
        _ = cycleTime S S 1 n j 0 := (cycle_start S n j).symm
        _ ≤ _ := (cycle_mono hd j).monotone hr.1
    rw [← cycle_end,← cycle_start]
    exact (h j hjn).old_value ho hd hj hi a (j*(S/n)) (R j)
  have he (j : ℕ) (hkj : k ≤ j) (hjn : j ≤ n) :
      R j (γ (j*(S/n))) = R k (γ (k*(S/n))) := by
    induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ j hkj ih => exact (hs j hkj hjn).trans (ih (Nat.le_of_succ_le hjn))
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  simpa only [mul_div_cancel₀ _ hp.ne'] using he n hk le_rfl

theorem AllCycles.old_run (h : AllCycles p S n γ) (ho : IsOpen Ω) (hd : 0 < S/n)
    (hj : p.Jacobian c (S/n)) (hn : 0 < n) (inside : ∀ t ∈ Icc 0 S, γ t ∈ Ω)
    (a : Plane → ℝ) (q : Vorticity Ω) :
    (p.stage ho hd hj).run c (S/n) q a n (γ S) = q (γ 0) := by
  simpa only [Nat.cast_zero,zero_mul,Stage.run] using
    h.retain ho hd hj hn (Nat.zero_le n) (by simpa using inside) a q

theorem AllCycles.entry_run (h : AllCycles p S n γ) (ho : IsOpen Ω) (hd : 0 < S/n)
    (hj : p.Jacobian c (S/n)) (hn : 0 < n) (l : VorticityLift c)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) S) (hit : γ t ∈ frontier Ω)
    (inside : ∀ s ∈ Ioc t S, γ s ∈ Ω)
    (off : ∀ j < n, ∀ k : ℕ, k ≤ 3 → γ (cycleTime S S 1 n j k) ∉ frontier Ω)
    {a : Plane → ℝ} (ha : tsupport a ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4)) (q : Vorticity Ω) :
    (p.stage ho hd hj).run c (S/n) q a n (γ S) = incoming a S n t * l.ζ (γ t) := by
  have hS := all_time hd hn
  obtain ⟨j,hj',r,hr,rfl⟩ := cover_cycles hS hn ht
  have hr' : r ∈ Ioo (0:ℝ) 3 := by
    refine ⟨hr.1.lt_of_ne ?_,hr.2.lt_of_ne ?_⟩
    · intro he
      exact off j hj' 0 (by decide) (by simpa only [Nat.cast_zero,he] using hit)
    · intro he
      exact off j hj' 3 le_rfl (by simpa only [Nat.cast_ofNat,he] using hit)
  have hi (s : ℝ) (hs : s ∈ Ioc r 3) : γ (cycleTime S S 1 n j s) ∈ Ω :=
    inside _ ⟨cycle_mono hd j hs.1,cycle_bound hS hj' ⟨hr.1.trans hs.1.le,hs.2⟩⟩
  have hafter (s : ℝ) (hs : s ∈ Icc (((j+1 : ℕ) : ℝ)*(S/n)) S) : γ s ∈ Ω := by
    apply inside
    refine ⟨(cycle_mono hd j hr'.2).trans_le ?_,hs.2⟩
    rw [cycle_end]
    exact hs.1
  rw [h.retain ho hd hj hn (k := j+1) hj' hafter a q, ← cycle_end,
    incoming_cycle ha hS hj' hr]
  exact (h j hj').entry_value ho hd hj l hr' hit hi ha (j*(S/n))
    ((p.stage ho hd hj).run c (S/n) q a j)

end LocalizedBoundary.Switched
