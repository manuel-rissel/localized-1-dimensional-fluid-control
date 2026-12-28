module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Families
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp

/-!
# Replacement with a cumulative cost for the prescribed force

A mesh step compares the actual evolution with a smooth reference. The
squared error of a free arc includes the integral of the squared rough
forcing on that arc. The smooth reference has an additional local
splitting defect of order Δ². The forcing costs telescope, even as the
number of rapidly implemented jumps tends to infinity.

Each step has a strict error budget. This leaves room to shorten the arc
and implement its ideal jump in the remaining time. A step may be chosen
after all preceding steps, including their actual endpoints, are fixed.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PairedMesh

open Set Filter Families
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X] {s T C L R u : ℝ}

/-- A uniform pointwise bound on a compact family is an open condition. -/
theorem open_tube {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : X × K → ℝ} (hc : Continuous E) (r : ℝ) :
    IsOpen {x : X | ∀ p : K, E (x,p) < r} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have hsub : ({x} : Set X) ×ˢ (univ : Set K) ⊆ {q | E q < r} := by
    rintro ⟨y,p⟩ ⟨hy,_⟩
    change y = x at hy
    subst y
    exact hx p
  obtain ⟨U,V,hU,_,hx',hV,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_lt hc continuous_const) hsub
  exact ⟨U,fun y hy p => h (show (y,p) ∈ U ×ˢ V from ⟨hy,hV (mem_univ p)⟩),
    hU,hx' (mem_singleton x)⟩

/-- The nominal final state can be approached by the same evolution at
slightly earlier times. -/
def Shortens (e : Evolution X) (a b : ℝ) (x y : X) : Prop :=
  ∀ η > 0, ∃ t ∈ Ioo a b, b - t < η ∧ ∃ y', e.reaches a t x y' ∧ dist y' y < η

theorem shorten_of_continuous {e : Evolution X} {a b : ℝ} (hab : a < b)
    {x : X} (F : ℝ → X) (hc : ContinuousWithinAt F (Icc a b) b)
    (hF : ∀ t ∈ Ioo a b, e.reaches a t x (F t)) :
    Shortens e a b x (F b) := by
  intro η hη
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp hc η hη
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (sub_pos.mpr hab) (lt_min hδ hη))
  rw [lt_min_iff,lt_min_iff] at hd'
  have ht : b-d ∈ Ioo a b := ⟨by linarith,sub_lt_self _ hd⟩
  refine ⟨b-d,ht,by linarith,F (b-d),hF _ ht,h (Ioo_subset_Icc_self ht) ?_⟩
  rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hd]
  exact hd'.2.1

/-- One jump is performed in the time saved from the preceding arc.
This step requires openness only in the state variable. -/
theorem implement {e : Evolution X} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ e.terminalTime)
    {x y z : X} (hfree : Shortens e a b x y) (hjump : e.Relates y z)
    {U : Set X} (ho : IsOpen U) (hz : z ∈ U) :
    ∃ w, e.reaches a b x w ∧ w ∈ U := by
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨δ,hδ,hrel⟩ := hjump ε hε
  obtain ⟨t,ht,hsmall,y',hy',hy⟩ := hfree δ hδ
  obtain ⟨w,hw,hclose⟩ := hrel t b (ha.trans ht.1.le) hb ht.2 hsmall y' hy
  exact ⟨w,e.concatenate hy' hw,hs hclose⟩

/-- A local defect of size L Δ² in the norm contributes at most
3 L Δ² to the squared error under the unit bootstrap bound. -/
theorem error_sq {x y r d : ℝ} (hx : 0 ≤ x) (hy : x ≤ y+d) (hb : y^2 ≤ r)
    (hr : r ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    x^2 ≤ r + 3*d := by
  have h : y ≤ 1 := by nlinarith
  nlinarith only [hb,pow_le_pow_left₀ hx hy 2,mul_le_mul_of_nonneg_right h hd,
    mul_le_mul_of_nonneg_right hd' hd]

/-- Choose a fine mesh after fixing the constants of the smooth
reference. The cumulative forcing cost q is independent of this choice. -/
theorem sufficiently_fine {q H : ℝ} (hH : 0 < H)
    (hsmall : (u + q) * Real.exp (C*T) < R) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → T/(n:ℝ) < H ∧
      (u + q + (L+1)*T^2/(n:ℝ)) * Real.exp (C*T) < R := by
  have hΔ : Tendsto (fun n : ℕ => T/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hD : Tendsto (fun n : ℕ => (L+1)*T^2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb := (hD.const_add (u+q)).mul_const (Real.exp (C*T))
  rw [add_zero] at hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hΔ.eventually (Iio_mem_nhds hH)).and
    (hb.eventually (Iio_mem_nhds hsmall)))
  exact ⟨N+1,by omega,fun n hn => hN n (by omega)⟩

private def budget (C L u Δ : ℝ) (Q : ℕ → ℝ) (k : ℕ) : ℝ :=
  (u + Q k + (k:ℝ) * ((L+1)*Δ^2)) * Real.exp (C*Δ)^k

private theorem budget_step {Δ : ℝ} (hΔ : 0 < Δ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    {Q : ℕ → ℝ} {k : ℕ} (hq : Q k ≤ Q (k+1)) :
    Real.exp (C*Δ) * (budget C L u Δ Q k + (Q (k+1) - Q k)) + L*Δ^2 <
      budget C L u Δ Q (k+1) := by
  let A := Real.exp (C*Δ)
  have ha : 1 ≤ A := Real.one_le_exp_iff.mpr (mul_nonneg hC hΔ.le)
  have hdiff := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
    (sub_nonneg.mpr hq) (one_le_pow₀ ha (n:=k))) (zero_le_one.trans ha)
  have hdef : L*Δ^2 < (L+1)*Δ^2*A^(k+1) := by
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right
      (show 0 ≤ (L+1)*Δ^2 by positivity) (one_le_pow₀ ha))
    exact mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hΔ)
  unfold budget
  rw [Nat.cast_succ]
  unfold A at *
  rw [pow_succ _ k] at hdef ⊢
  linarith only [hdiff,hdef]

private theorem budget_lt {Q : ℕ → ℝ} {n : ℕ}
    (hT : 0 < T) (hn : 0 < n) (hC : 0 ≤ C) (hL : 0 ≤ L) (hu : 0 ≤ u)
    (hq0 : Q 0 = 0) (hq : ∀ i j, i ≤ j → j ≤ n → Q i ≤ Q j)
    (hbound : (u + Q n + (L+1)*T^2/(n:ℝ)) * Real.exp (C*T) < R)
    {k : ℕ} (hk : k ≤ n) : budget C L u (T/n) Q k < R := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let Δ := T / (n:ℝ)
  have hΔ := div_pos hT hn'
  have hA : 1 ≤ Real.exp (C*Δ) := Real.one_le_exp_iff.mpr (mul_nonneg hC hΔ.le)
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hqk : 0 ≤ Q k := hq0 ▸ hq 0 k (Nat.zero_le k) hk
  have hqn : 0 ≤ Q n := hqk.trans (hq k n hk le_rfl)
  have hmono : budget C L u Δ Q k ≤ budget C L u Δ Q n :=
    mul_le_mul (add_le_add (add_le_add le_rfl (hq k n hk le_rfl))
      (mul_le_mul_of_nonneg_right hkn (by positivity)))
      (pow_le_pow_right₀ hA hk) (by positivity) (by positivity)
  refine hmono.trans_lt ?_
  unfold budget
  rw [← Real.exp_nat_mul,show (n:ℝ)*(C*Δ) = C*T by unfold Δ; field_simp,
    show (n:ℝ)*((L+1)*Δ^2) = (L+1)*T^2/n by unfold Δ; field_simp]
  exact hbound

/-- At time s+kΔ the tube U k r encodes squared error strictly below r.
The actual state and the reference may have different regularities.
The cumulative integral Q k of the prescribed-force error is added once
per interval, before amplification by the exponential stability factor. -/
theorem mesh (e : Evolution X) (s T : ℝ) (n : ℕ)
    (U : ℕ → ℝ → Set X) (Q : ℕ → ℝ)
    (hs : 0 ≤ s) (hsT : s+T ≤ e.terminalTime) (hT : 0 < T) (hn : 0 < n)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hu : 0 < u)
    (hq0 : Q 0 = 0) (hq : ∀ i j, i ≤ j → j ≤ n → Q i ≤ Q j)
    (hopen : ∀ k ≤ n, ∀ r, IsOpen (U k r))
    (hmono : ∀ k ≤ n, Monotone (U k))
    (hbound : (u + Q n + (L+1)*T^2/(n:ℝ)) * Real.exp (C*T) < R)
    (hstep : ∀ k < n, ∀ r b : ℝ, 0 < r → r < R → b < R →
      Real.exp (C*(T/n)) * (r + (Q (k+1) - Q k)) + L*(T/n)^2 < b →
      ∀ x ∈ U k r, ∃ y z, Shortens e (s + k*(T/n)) (s + k*(T/n) + T/n) x y ∧
        e.Relates y z ∧ z ∈ U (k+1) b)
    (x : X) (hx : x ∈ U 0 u) :
    ∃ y z, Shortens e s (s+T) x y ∧ e.Relates y z ∧ z ∈ U n R := by
  let Δ := T/(n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hΔ : 0 < Δ := div_pos hT hn'
  have hlen : (n:ℝ)*Δ = T := by unfold Δ; field_simp
  let B := budget C L u Δ Q
  have hb : ∀ k ≤ n, B k < R :=
    fun _ hk => budget_lt hT hn hC hL hu.le hq0 hq hbound hk
  have ha : ∀ k ≤ n, ∃ y, ((k = 0 ∧ y = x) ∨ (e.reaches s (s+k*Δ) x y ∧
      ∃ w z, Shortens e s (s+k*Δ) x w ∧ e.Relates w z ∧ z ∈ U k (B k))) ∧
      y ∈ U k (B k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨x,Or.inl ⟨rfl,rfl⟩,?_⟩
      simpa only [B,budget,hq0,Nat.cast_zero,zero_mul,pow_zero,mul_one,add_zero] using hx
    | succ k ih =>
      intro hkn
      have hlt : k < n := hkn
      have hk := hlt.le
      obtain ⟨w,hw,hw'⟩ := ih hk
      have hqk : 0 ≤ Q k := hq0 ▸ hq 0 k (Nat.zero_le k) hk
      have hbpos : 0 < B k := by unfold B budget; positivity
      have hnext : Real.exp (C*Δ) * (B k + (Q (k+1)-Q k)) + L*Δ^2 < B (k+1) :=
        budget_step hΔ hC hL (hq k (k+1) (Nat.le_succ k) hkn)
      obtain ⟨y,z,hfree,hjump,hz⟩ := hstep k hlt (B k) (B (k+1)) hbpos
        (hb k hk) (hb _ hkn) hnext w hw'
      have heq : s + k*Δ + Δ = s + ((k+1 : ℕ):ℝ)*Δ := by rw [Nat.cast_succ]; ring
      have hstart : 0 ≤ s+k*Δ := by positivity
      have hend : s + k*Δ + Δ ≤ e.terminalTime := by
        rw [heq]
        have he := mul_le_mul_of_nonneg_right
          (show ((k+1 : ℕ):ℝ) ≤ n by exact_mod_cast hkn) hΔ.le
        exact (add_le_add le_rfl (he.trans_eq hlen)).trans hsT
      obtain ⟨u',hreach,hu'⟩ := implement hstart hend hfree hjump (hopen _ hkn _) hz
      rw [heq] at hreach
      -- Keep the last impulse separate, so another Euler arc can follow it.
      rw [heq] at hfree
      refine ⟨u',Or.inr ⟨?_,y,z,?_,hjump,hz⟩,hu'⟩
      · rcases hw with ⟨rfl,rfl⟩ | hw
        · simpa only [Nat.cast_zero,zero_mul,add_zero] using hreach
        · exact e.concatenate hw.1 hreach
      · rcases hw with ⟨rfl,rfl⟩ | hw
        · simpa only [Nat.cast_zero,zero_mul,add_zero] using hfree
        intro ε hε
        obtain ⟨t,ht,ht',w',hw',hnear⟩ := hfree ε hε
        exact ⟨t,⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) ht.1,ht.2⟩,ht',
          w',e.concatenate hw.1 hw',hnear⟩
  obtain ⟨y,hy,_⟩ := ha n le_rfl
  rw [hlen] at hy
  obtain ⟨_,w,z,hf,hj,hz⟩ := hy.resolve_left (fun h => hn.ne' h.1)
  exact ⟨w,z,hf,hj,hmono n le_rfl (hb _ le_rfl).le hz⟩

end ControlFoundations.PairedMesh
