module
public import SingleControl.OneStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Iteration of the four-leg word -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Metric Real
open scoped Topology

def run (u : Plane → ℝ → Plane) (s : ℝ) (x : Plane) (i : ℕ) :=
  (fun y => u y s)^[i] x

variable {K : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)
    {V : Plane → Plane} {R M N L δ s T : ℝ}

theorem track {u : Plane → ℝ → Plane} (hu : Consistent u V (R+1) M)
    (hv : Consistent (square g) g.Z (R+1) N)
    (hl : ∀ x ∈ closedBall (0:Plane) (R+1), ∀ y ∈ closedBall (0:Plane) (R+1),
      dist (V x) (V y) ≤ L * dist x y)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {n : ℕ} (hs : s ∈ Icc (0:ℝ) 1)
    (hb : budget L (s^2) (δ+(M+N)*s) n ≤ 1)
    {x : Plane} (hr : ∀ t ∈ Icc 0 (n*s^2:ℝ), ‖g.Φ t x‖ ≤ R ∧
      dist (V (g.Φ t x)) (g.Z (g.Φ t x)) ≤ δ) :
    ∀ i ≤ n, dist (run u s x i) (g.Φ (i*s^2) x) ≤ budget L (s^2) (δ+(M+N)*s) i := by
  have hs' := hs.1
  refine accumulation hL (sq_nonneg _) (by positivity) (by simp [run,g.identity]) ?_ hb
  intro i hi he
  let y := g.Φ (i*s^2) x
  have ht : (i:ℝ)*s^2 ∈ Icc 0 (n*s^2:ℝ) :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (sq_nonneg _)⟩
  obtain ⟨hy,hd⟩ := hr _ ht
  have hxy : run u s x i ∈ closedBall (0:Plane) (R+1) := by
    rw [mem_closedBall]
    apply (dist_triangle _ y _).trans
    rw [dist_zero_right,add_comm R]
    exact add_le_add he hy
  have hy' : y ∈ closedBall (0:Plane) (R+1) := by
    rw [mem_closedBall,dist_zero_right]
    exact hy.trans (le_add_of_nonneg_right zero_le_one)
  have h₁ : run u s x (i+1) = u (run u s x i) s := Function.iterate_succ_apply' _ _ _
  have h₂ : g.Φ ((↑(i+1:ℕ):ℝ)*s^2) x = square g y s := by
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,g.group]
    rfl
  rw [h₁,h₂]
  exact one_step hu hv hxy hy' (hl _ hxy _ hy') hd hs

end SingleControl.Bracket
