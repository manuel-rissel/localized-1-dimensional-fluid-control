module
public import SingleControl.UniformReturnLeg

/-! Account for the three changes of leading velocity along a round trip. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}
variable {J : Type} [MetricSpace J] [CompactSpace J]
  {N A : C(J,ℝ)} {Y : Motion Ω} {Z Z' : Curve Ω J} {S s t ε δ : ℝ}
  {x y : X Ω}
variable {D : Data Ω} {B : Set (Solenoidal Ω)} {hl : 0 < l}
  {k : VelocityInterpolation Ω K}
variable {p : Curve Ω J} {j : Labels Ω l L R T J} {H₀ : ℝ}
  {U : ℝ × J → Data Ω} {P : ℝ → Data Ω}
variable {f g u₀ : Family Ω l L R T} {r : ℝ}

def Ride (dom : Domain Ω Γ) (w : ι → X Ω) (hl : 0 < l) (B : Set (Solenoidal Ω))
    (M h H₀ c a b : ℝ) (f g : Family Ω l L R T) :=
  Moves (clock dom w hl L R T) B M a b f g (expense h H₀ a b)
    (charge h (residualCost dom h c) a b)

theorem Ride.append (p : Ride dom w hl B M h H₀ c a r f g)
    (q : Ride dom w hl B M h H₀ c r b g u₀) (hh : 0 < h) (h₀ : 0 ≤ H₀)
    (ha : 0 ≤ a) (har : a ≤ r) (hrb : r ≤ b) (hb : b ≤ T) :
    Ride dom w hl B M h H₀ c a b f u₀ := by
  have he : expense h H₀ a b = expense h H₀ a r + expense h H₀ r b := by
    unfold expense
    ring
  rw [Ride,he,charge_add ha har hrb hb]
  exact Moves.trans p q har (hrb.trans hb)
    (mul_nonneg (sub_nonneg.mpr har) (by unfold rate; positivity))
    (charge_nonneg hh hrb)

theorem Ride.jump {z : Solenoidal Ω} (hB : IsCompact B) (hM : 0 < M)
    (hz : z ∈ translations dom w hl L R T) (d : ℝ)
    (he : ∀ α q x, g α q x = f α q x + d • z) :
    Ride dom w hl B M h H₀ c a a f g := by
  have h₁ : expense h H₀ a a = 0 := by simp [expense]
  have h₂ : charge (Ω := Ω) (l := l) (L := L) (R := R) (T := T)
      h (residualCost dom h c) a a = 0 := by funext q; simp [charge]
  rw [Ride,h₁,h₂,show g = _ from funext fun α => funext fun q => funext (he α q)]
  exact Moves.jump hB hM hz a f (ContinuousMap.const ℝ d)

theorem view_neg (dom : Domain Ω Γ) (P : Data Ω) : view dom (-P) = -view dom P := by
  unfold view state
  rw [Prod.fst_neg,map_neg,map_neg]

omit [CompactSpace J] in
theorem backward_start (hB : IsCompact B) (hM : 0 < M)
    (hend : view dom (Y.q S) ∈ translations dom w hl L R T) :
    Ride dom w hl B M h H₀ c a a (target dom j Z S)
      (high dom j (Y.backward S) (Z.backward S) h 0) := by
  apply Ride.jump hB hM hend (-h⁻¹)
  intro α q x
  change view dom (Z.q (S-0,j α q x)) + h⁻¹ • view dom (-Y.q (S-0)) = _
  rw [sub_zero,view_neg,smul_neg,_root_.neg_smul (h⁻¹) (view dom (Y.q S))]
  rfl

omit [CompactSpace J] in
theorem backward_switch (hB : IsCompact B) (hM : 0 < M)
    (hstart : view dom (Y.q 0) ∈ translations dom w hl L R T) :
    Ride dom w hl B M h H₀ c a a (high dom j (Y.backward S) (Z.backward S) h S)
      (high dom j Y Z h 0) := by
  apply Ride.jump hB hM hstart (h⁻¹ + h⁻¹)
  intro α q x
  change view dom (Z.q (0,j α q x)) + h⁻¹ • view dom (Y.q 0) =
    view dom (Z.q (S-S,j α q x)) + h⁻¹ • view dom (-Y.q (S-S)) + _
  rw [sub_self,view_neg,smul_neg,add_smul]
  abel

omit [CompactSpace J] in
theorem forward_stop (hB : IsCompact B) (hM : 0 < M)
    (hend : view dom (Y.q S) ∈ translations dom w hl L R T) :
    Ride dom w hl B M h H₀ c a a (high dom j Y Z h S) (target dom j Z S) := by
  apply Ride.jump hB hM hend (-h⁻¹)
  intro α q x
  rw [high,_root_.neg_smul (h⁻¹) (view dom (Y.q S)),add_neg_cancel_right]

end Bounded
end SingleControl.UniformReturn
