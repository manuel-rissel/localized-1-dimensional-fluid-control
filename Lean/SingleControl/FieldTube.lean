module
public import SingleControl.Generated
import Mathlib.Tactic.Positivity

/-! # Tracking an ideal motion by a Lie polynomial in a compact tube

Only the Lipschitz bound of the ideal field enters the exponential.
Consequently a uniform approximation of the velocity in the tube suffices.
-/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter Metric Real
open scoped Topology ContDiff

variable {K C U D : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)
    {A : Fields} {u : Plane → ℝ → Plane} {V : Plane → Plane}
    {s L δ R M N r T : ℝ}

def tube (g : Extension.Flow K ψ) (C : Set Plane) (T r : ℝ) :=
  cthickening r (joint g '' (Icc 0 T ×ˢ C))

theorem tube_mem {x y : Plane} {t : ℝ} (hx : x ∈ C) (ht : t ∈ Icc 0 T)
    (hy : dist y (g.Φ t x) ≤ r) : y ∈ tube g C T r :=
  mem_cthickening_of_dist_le _ _ _ _ ⟨(t,x),⟨ht,hx⟩,rfl⟩ hy

theorem tube_track_in {W : Set Plane}
    (hW : ∀ f, Moves A U C f → MapsTo f C W)
    (hd : tube g C T r ⊆ D) (hi : D ⊆ U) (hr : 0 ≤ r)
    (ho : D ⊆ closedBall (0:Plane) R)
    (hu : Consistent u V R M) (hv : Consistent (square g) g.Z R N)
    (hl : ∀ x ∈ D, ∀ y ∈ D, dist (g.Z x) (g.Z y) ≤ L * dist x y)
    (ha : ∀ x ∈ D, x ∈ W → dist (g.Z x) (V x) ≤ δ) (hm : Moves A U D (fun x => u x s))
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {n : ℕ} (hs : s ∈ Icc (0:ℝ) 1) (ht : (n:ℝ) * s^2 = T)
    (hb : budget L (s^2) (δ+(N+M)*s) n ≤ r) :
    ∀ i ≤ n, Moves A U C (fun x => run u s x i) ∧
      ∀ x ∈ C, dist (g.Φ (i*s^2) x) (run u s x i) ≤ budget L (s^2) (δ+(N+M)*s) i := by
  have hs' := hs.1
  have htt (i : ℕ) (h : i ≤ n) : (i:ℝ) * s^2 ∈ Icc (0:ℝ) T :=
    ⟨by positivity,(mul_le_mul_of_nonneg_right (by exact_mod_cast h : (i:ℝ) ≤ n)
      (sq_nonneg s)).trans_eq ht⟩
  have hη : 0 ≤ δ+(N+M)*s := by positivity
  intro i hindex
  induction i with
  | zero =>
    have h : (0:ℝ) ∈ Icc (0:ℝ) T := by simpa using htt 0 (Nat.zero_le n)
    have hC : C ⊆ U := fun x hx =>
       hi (hd (tube_mem g hx h (by simpa [g.identity] using hr : dist x (g.Φ 0 x) ≤ r)))
    exact ⟨Moves.stay hC,by simp [g.identity,run,budget]⟩
  | succ i ih =>
    have hii : i ≤ n := Nat.le_of_lt hindex
    obtain ⟨hmove,herr⟩ := ih hii
    have he (x : Plane) : run u s x (i+1) = u (run u s x i) s :=
      Function.iterate_succ_apply' _ _ _
    have hmem (x) (hx : x ∈ C) : run u s x i ∈ D := by
      apply hd
      apply tube_mem g hx (htt i hii)
      rw [dist_comm]
      exact (herr x hx).trans ((budget_mono hL (sq_nonneg s) hη hii).trans hb)
    constructor
    · simp_rw [he]
      apply Moves.comp hmove (hm.mono ?_)
      rintro _ ⟨x,hx,rfl⟩
      exact hmem x hx
    intro x hx
    let y := g.Φ (i*s^2) x
    have hy : y ∈ D := hd (tube_mem g hx (htt i hii) (by simp [y,hr]))
    have hstep : g.Φ ((↑(i+1:ℕ):ℝ)*s^2) x = square g y s := by
      rw [Nat.cast_succ,add_mul,one_mul,add_comm,g.group]
      rfl
    rw [he,hstep]
    have hm' := hmem x hx
    exact (one_step hv hu (ho hy) (ho hm') (hl y hy _ hm') (ha _ hm' (hW _ hmove hx)) hs).trans
      ((add_le_add_left (mul_le_mul_of_nonneg_left (herr x hx) (by positivity)) _).trans
        (budget_step hL (sq_nonneg s) hη i))

theorem tube_track (hd : tube g C T r ⊆ D) (hi : D ⊆ U) (hr : 0 ≤ r)
    (ho : D ⊆ closedBall (0:Plane) R)
    (hu : Consistent u V R M) (hv : Consistent (square g) g.Z R N)
    (hl : ∀ x ∈ D, ∀ y ∈ D, dist (g.Z x) (g.Z y) ≤ L * dist x y)
    (ha : ∀ x ∈ D, dist (g.Z x) (V x) ≤ δ) (hm : Moves A U D (fun x => u x s))
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {n : ℕ} (hs : s ∈ Icc (0:ℝ) 1) (ht : (n:ℝ) * s^2 = T)
    (hb : budget L (s^2) (δ+(N+M)*s) n ≤ r) :
    ∀ i ≤ n, Moves A U C (fun x => run u s x i) ∧
      ∀ x ∈ C, dist (g.Φ (i*s^2) x) (run u s x i) ≤ budget L (s^2) (δ+(N+M)*s) i := by
  exact tube_track_in g (W := univ) (fun _ _ _ _ => mem_univ _) hd hi hr ho hu hv hl
    (fun x hx _ => ha x hx) hm hL hδ hM hN hs ht hb

end SingleControl.Bracket
