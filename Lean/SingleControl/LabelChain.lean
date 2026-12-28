module
public import SingleControl.LabelCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Accumulation of nonlinear errors in the initial coordinates -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}
variable {Y Z} {b b' t' q M M' N ρ ρ' B ε η ι : ℝ} {H I : Set Plane}
  {a : Plane → ℝ → Plane} {x y z : Scalar Ω}


inductive Chain (Ω I : Set Plane) (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    (R d σ q : ℝ) (x : Scalar Ω) (M : ℝ) : ℕ → Scalar Ω → ℝ → Prop
  | start : Chain Ω I Y Z R d σ q x M 0 x M
  | append {n : ℕ} {y z : Scalar Ω} {A B : ℝ} :
      Chain Ω I Y Z R d σ q x M n y A → FollowsCycle Ω I Y Z R d σ q y z A B →
      Chain Ω I Y Z R d σ q x M (n+1) z B

variable {n : ℕ}

theorem Chain.monotone (h : Chain Ω I Y Z R d σ q x M n z M') : M ≤ M' := by
  induction h with
  | start => exact le_rfl
  | append _ h ih => exact ih.trans h.1

theorem Chain.transport (h : Chain Ω I Y Z R d σ q x M n z M')
    (hg : Guard Y Z Ω I C H T R r d) (hl : Uniform Y Z T R L) (hs : Sample H f M N)
    (hq : q ∈ Icc (0:ℝ) d) (he : 0 ≤ ε)
    (hσ : σ ∈ Icc (0:ℝ) r) (hσ' : σ ≤ 1)
    (hx : Tracks (region Y Z 0 0 C r) x (f ∘ label Y Z 0 0) B M ε)
    (ht : (n:ℝ)*(σ^3*gain) ≤ T) :
    Tracks (region Y Z (n*(σ^3*gain)) 0 C (r-n*(2*(L*q)))) z
      (f ∘ label Y Z (n*(σ^3*gain)) 0) (B+n*(2*q)) M' (ε+n*toll N L q) := by
  have hs₀ := mul_nonneg (pow_nonneg hσ.1 3) gain_pos.le
  have hq₀ := hq.1
  have hu := mul_nonneg hl.1 hq.1
  have hv := hs.1
  induction h with
  | start => simpa using hx
  | @append n y z A A' h h' ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ht
    have hi := ih ((le_add_of_nonneg_right hs₀).trans ht)
    have hh := h'.transport hg hl (hs.enlarge h.monotone) (sub_le_self _ (by positivity))
      hq (by unfold toll; positivity) hσ hσ' (mul_nonneg (Nat.cast_nonneg _) hs₀) ht hi
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      show r-((n:ℝ)+1)*(2*(L*q)) = r-n*(2*(L*q))-2*(L*q) by ring]
    exact hh.enlarge (by apply le_of_eq; ring) le_rfl (by apply le_of_eq; ring)

theorem Tracks.restrict (h : Tracks E x f B M ε) (ha : A ⊆ E) :
    Tracks A x f B M ε := by
  obtain ⟨p,hp,hm,hi⟩ := h
  exact ⟨p,hp,hm,hi.mono (fun _ hx hy => hx (ha hy))⟩

end SingleControl.Reversal
