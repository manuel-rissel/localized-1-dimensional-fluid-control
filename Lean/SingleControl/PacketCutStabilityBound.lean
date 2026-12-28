module
public import SingleControl.PacketCutInverseUnique
public import SingleControl.PacketCutTest
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform stability constants of a frozen elementary leg

The compactified lift controls all incident angles and all positive
depths, including arbitrarily deep starts. Translating a whole unit
ball by the same amount also controls local Lipschitz constants.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set Metric Filter
open scoped NNReal ContDiff Topology

variable {U : Set ℝ} {A : ℝ} {b x y : Pt}

def legLift (l : Leg U) (p : E) : Pt :=
  l.time • (lift (.leaf l.n l.hn l.sine l.a) p).2

theorem legLift_smooth (l : Leg U) : ContDiff ℝ ∞ (legLift l) :=
  (contDiff_const (c := l.time)).smul (lift_smooth (.leaf l.n l.hn l.sine l.a)).snd

theorem legLift_shift (l : Leg U) (b : Pt) (m : ℤ) {q : ℝ} (hq : 0 < q) (x : Pt) :
    l.velocity b (x + offset q + turn m) = legLift l ((b,q),x) := by
  let p : E := ((b,q),x)
  let P : Term U := .leaf l.n l.hn l.sine l.a
  have he := Leg.velocity_eq l (b := b) (z := restore m p)
    (X := lift P) (τ := l.time) rfl rfl
  rw [lift_restore P m (show p.1.2 ≠ 0 from hq.ne')] at he
  exact he

/-- One translation works for every point in the unit ball. -/
theorem local_lift (A : ℝ) :
    ∃ B : ℝ, ∀ b : Pt, ‖b‖ ≤ A → ∀ x : Pt, 0 ≤ x.2 →
      ∃ p : Pt → E, (∀ l : Leg U, ∀ y, l.velocity b y = legLift l (p y)) ∧
        (∀ y, dist y x ≤ 1 → p y ∈ closedBall (0:E) B) ∧
        ∀ y, dist (p y) (p x) = dist y x := by
  let a : Pt := (0,1)
  let R := max (2*Real.pi) (1+1)
  refine ⟨max (max A 1) (1 + (R + ‖a‖)),fun b hb x hx => ?_⟩
  obtain ⟨m,q,z,hq,hq',he,hz,_⟩ := center_initial (R := 1) zero_lt_one zero_lt_one
    (x+a) (by simp [a,hx])
  let p (y : Pt) : E := ((b,q),y-x+(z-a))
  have hp (y : Pt) : dist (p y) (p x) = dist y x := by
    unfold p
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact (dist_add_right _ _ _).trans (dist_sub_right _ _ _)
  refine ⟨p,?_,?_,hp⟩
  · intro l y
    rw [← legLift_shift l b m hq (y-x+(z-a))]
    congr 1
    rw [show y-x+(z-a)+offset q+turn m = y-x+(z+offset q+turn m)-a by abel,he]
    abel
  · intro y hy
    rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def]
    refine max_le_max (max_le_max hb (by change ‖q‖ ≤ 1; rwa [Real.norm_eq_abs,abs_of_pos hq])) ?_
    apply (norm_add_le _ _).trans
    exact add_le_add (by rwa [← dist_eq_norm]) ((norm_sub_le _ _).trans (add_le_add hz le_rfl))

/-- Uniformly bounded, Lipschitz velocities on the entire closed half-plane. -/
theorem leg_bounds (l : Leg U) (A : ℝ) :
    ∃ (M : ℝ) (K : ℝ≥0), 0 ≤ M ∧ ∀ b : Pt, ‖b‖ ≤ A →
      (∀ x : Pt, 0 ≤ x.2 → ‖l.velocity b x‖ ≤ M) ∧
      ∀ x y : Pt, 0 ≤ x.2 → 0 ≤ y.2 → dist (l.velocity b x) (l.velocity b y) ≤ K * dist x y := by
  obtain ⟨B,hB⟩ := local_lift (U := U) A
  have hc := isCompact_closedBall (0:E) B
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (legLift_smooth l).continuous.continuousOn
  obtain ⟨L,hL⟩ := (legLift_smooth l).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) hc
  let K : ℝ≥0 := ⟨max (L:ℝ) (|M|+|M|), le_trans L.coe_nonneg (le_max_left _ _)⟩
  refine ⟨|M|,K,abs_nonneg _,fun b hb => ?_⟩
  have bound (x : Pt) (hx : 0 ≤ x.2) : ‖l.velocity b x‖ ≤ |M| := by
    obtain ⟨p,he,hp,_⟩ := hB b hb x hx
    rw [he l]
    exact (hM _ (hp x (by simp))).trans (le_abs_self _)
  refine ⟨bound,?_⟩
  intro x y hx hy
  rcases le_or_gt (dist x y) 1 with h|h
  · obtain ⟨p,he,hp,hd⟩ := hB b hb y hy
    rw [he l,he l y]
    apply (hL.dist_le_mul _ (hp x h) _ (hp y (by simp))).trans
    rw [hd]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · rw [dist_eq_norm (l.velocity _ _)]
    apply (norm_sub_le _ _).trans
    exact (add_le_add (bound _ hx) (bound _ hy)).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right K.coe_nonneg h.le))

def wallProj (x : Pt) : Pt := (x.1,max x.2 0)

theorem wallProj_dist (x y : Pt) : dist (wallProj x) (wallProj y) ≤ dist x y := by
  have h := lipschitzWith_max.dist_le_mul (x.2,0) (y.2,0)
  simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,NNReal.coe_one,one_mul] at h
  rw [Prod.dist_eq,Prod.dist_eq]
  exact max_le_max le_rfl h

theorem wallProj_eq (hx : 0 ≤ x.2) : wallProj x = x := by simp [wallProj,max_eq_left hx]

theorem extended_leg (l : Leg U) (A : ℝ) :
    ∃ (M : ℝ) (K : ℝ≥0), 0 ≤ M ∧ ∀ b : Pt, ‖b‖ ≤ A →
      (∀ x, ‖(l.velocity b ∘ wallProj) x‖ ≤ M) ∧ LipschitzWith K (l.velocity b ∘ wallProj) := by
  obtain ⟨M,K,hm,h⟩ := leg_bounds l A
  refine ⟨M,K,hm,fun b hb => ⟨fun x => (h b hb).1 _ (le_max_right _ _),?_⟩⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact ((h b hb).2 (wallProj x) (wallProj y) (le_max_right _ _) (le_max_right _ _)).trans
    (mul_le_mul_of_nonneg_left (wallProj_dist _ _) K.coe_nonneg)

end SingleControl.PacketCut
