module
public import SingleControl.WavePacketOffset
public import SingleControl.WavePacketLift
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Restoring the lifted angle and depth without changing the script -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word
open Set

variable {U : Set ℝ} {C : Set E} {W : Script} {x y : E}

/-- Set the auxiliary parameter to one and translate back in both position coordinates. -/
def restore (m : ℤ) (y : E) : E :=
  ((y.1.1,1), y.2 + offset y.1.2 + ((m:ℝ) * (2*Real.pi),0))

theorem restore_dist (m : ℤ) (h : x.1 = y.1) :
    dist (restore m x).2 (restore m y).2 = dist x.2 y.2 := by
  simp only [restore,h,dist_add_right]

theorem restore_shift (m : ℤ) (h : x.1 = y.1) :
    restore m x - x = restore m y - y := by
  apply Prod.ext
  · simp only [restore,Prod.fst_sub,h]
  · simp only [restore,Prod.snd_sub,h,add_assoc,add_sub_cancel_left]

theorem translated_restore {F : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ}
    (hp : ∀ b D, Function.Periodic (fun r => F b (r,D)) (2*Real.pi))
    (m : ℤ) (hq : x.1.2 ≠ 0) :
    translated F (restore m x) = translated F x := by
  have he : offset 1 = 0 := by simp [offset]
  have hh (z : ℝ × ℝ) : F x.1.1 (z + ((m:ℝ) * (2*Real.pi),0)) = F x.1.1 z := by
    obtain ⟨r,D⟩ := z
    rw [Prod.mk_add_mk,add_zero]
    exact (hp _ D).int_mul m r
  simp only [restore,translated,ite_eq_right one_ne_zero,ite_eq_right hq,he,add_zero,hh]

theorem lift_restore (P : Term U) (m : ℤ) (hq : x.1.2 ≠ 0) :
    lift P (restore m x) = lift P x :=
  translated_restore (F := fun b => P.evalField b.1 b.2)
    (fun b D r => P.evalField_periodic b.1 b.2 r D) m hq

theorem elementary_restore {X : VF} (hX : X ∈ elementary U) (m : ℤ) (hq : x.1.2 ≠ 0) :
    X (restore m x) = X x := by
  obtain ⟨n,hn,sine,a,rfl⟩ := hX
  exact lift_restore _ m hq

/-- Shrinking the allowed set to the initial parameter fibre preserves even
the intermediate parts of every leg. -/
theorem Run.fiber (h : Run (elementary U) C W x y) :
    Run (elementary U) (C ∩ {z | z.1 = x.1}) W x y := by
  induction h with
  | nil hx => exact .nil ⟨hx,rfl⟩
  | leg hX a u hu hc =>
    exact .leg hX a u hu fun t ht => ⟨hc t ht,leg_frozen hX hu t ht⟩
  | append h _ ih ik =>
    exact ih.append (ik.mono (fun _ hz => ⟨hz.1,Eq.trans hz.2 h.frozen⟩))

/-- Restore every leg with the same signed field and duration. For endpoint
derivatives, translate the original curve by a fixed vector on the whole
real line. Constancy of the parameters is needed only on the leg itself. -/
theorem Run.decode (h : Run (elementary U) C W x y) (m : ℤ) (hq : x.1.2 ≠ 0) :
    Run (elementary U) (restore m '' C) W (restore m x) (restore m y) := by
  induction h with
  | nil hx => exact .nil (mem_image_of_mem _ hx)
  | @leg X hX a u hu hc =>
    let d := restore m (u 0) - u 0
    let v (t : ℝ) := u t + d
    have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : v t = restore m (u t) := by
      unfold v d
      rw [← restore_shift m (leg_frozen hX hu t ht), add_comm, sub_add_cancel]
    have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt v (a • X (v t)) t := by
      have hq' : (u t).1.2 ≠ 0 := by rw [leg_frozen hX hu t ht]; exact hq
      rw [hv t ht,elementary_restore hX m hq']
      exact (hu t ht).add_const d
    have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : v t ∈ restore m '' C :=
      ⟨u t,hc t ht,(hv t ht).symm⟩
    rw [← hv 0 (left_mem_Icc.mpr zero_le_one),← hv 1 (right_mem_Icc.mpr zero_le_one)]
    exact .leg hX a v hd hi
  | append h _ ih ik =>
    exact (ih hq).append (ik (by rw [h.frozen]; exact hq))

end SingleControl.WavePacket.Word
