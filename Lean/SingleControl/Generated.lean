module
public import SingleControl.Words
import Mathlib.Tactic.Module

/-! # The linear space of second order motions obtainable by signed words -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter
open scoped Topology ContDiff

structure Scheme (A : Fields) (U : Set Plane) (u : Plane → ℝ → Plane)
    (V : Plane → Plane) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => u p.2 p.1)
  small : Small A U u
  jet : ∀ {x a : Plane} {c : ℝ → Plane}, Jet c x 0 a →
    Jet (fun t => u (c t) t) x 0 ((2:ℝ) • V x + a)

variable {A : Fields} {U : Set Plane} {u v : Plane → ℝ → Plane} {V W : Plane → Plane}

theorem Scheme.base (h : Scheme A U u V) (x : Plane) : Jet (u x) x 0 ((2:ℝ) • V x) := by
  simpa using h.jet (start x)

theorem Scheme.sum (ho : IsOpen U) (h : Scheme A U u V) (k : Scheme A U v W) :
    Scheme A U (fun x t => u (v x t) t) (V + W) := by
  refine ⟨h.smooth.comp (contDiff_fst.prodMk k.smooth),Small.thenDo ho h.small k.small k.smooth.continuous (fun x => (k.base x).value),?_⟩
  intro x a c hc
  simpa only [Pi.add_apply,smul_add,add_assoc] using h.jet (k.jet hc)

def generated (A : Fields) (U : Set Plane) (ho : IsOpen U) :
    Submodule ℝ (Plane → Plane) where
  carrier := {V | ∀ r : ℝ, ∃ u, Scheme A U u (r • V)}
  zero_mem' := by
    intro r
    refine ⟨fun x _ => x,contDiff_snd,fun _ _ h => Eventually.of_forall fun _ => .stay h,?_⟩
    intro x a c hc
    simpa using hc
  add_mem' := by
    intro V W h k r
    obtain ⟨u,hu⟩ := h r
    obtain ⟨v,hv⟩ := k r
    rw [smul_add]
    exact ⟨_,hu.sum ho hv⟩
  smul_mem' := by
    intro c V h r
    rw [smul_smul]
    exact h (r*c)

structure Prefix (A : Fields) (U : Set Plane) (u : Plane → ℝ → Plane) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => u p.2 p.1)
  small : Small A U u
  zero : ∀ x, u x 0 = x

theorem empty : Prefix A U (fun x _ => x) :=
  ⟨contDiff_snd,fun _ _ h => Eventually.of_forall fun _ => .stay h,fun _ => rfl⟩

variable {K D : Set Plane} {ψ φ : Plane → ℝ} (g : Extension.Flow K ψ) (h : Extension.Flow D φ)

theorem Prefix.more (h : Prefix A U u) (ho : IsOpen U) (hg : g.Z ∈ A) (r : ℝ) :
    Prefix A U (fun x => leg g r (u x)) :=
  ⟨joint_leg g r h.smooth,Small.thenDo ho (small_flow g hg ho r) h.small h.smooth.continuous
    h.zero, fun x => by simp [leg,g.identity,h.zero]⟩

theorem bracket_mem (ho : IsOpen U) (hg : g.Z ∈ A) (hh : h.Z ∈ A) :
    commutator g.Z h.Z ∈ generated A U ho := by
  intro r
  have h₁ := empty.more g ho hg r
  have h₂ := h₁.more h ho hh 1
  have h₃ := h₂.more g ho hg (-r)
  have h₄ := h₃.more h ho hh (-1)
  refine ⟨_,h₄.smooth,h₄.small,?_⟩
  intro x a c hc
  have H := step h (-1) (step g (-r) (step h 1 (step g r hc)))
  simp only [one_smul,neg_smul,add_zero,map_add,map_neg,map_zero,map_smul,smul_zero] at H
  simp only [Pi.smul_apply,commutator]
  convert H using 1 <;> first | rfl | module

theorem local_word (ho : IsOpen U) (h : V ∈ generated A U ho) (R : ℝ) :
    ∃ u M, Small A U u ∧ 0 ≤ M ∧ Consistent u V R M := by
  obtain ⟨u,hu⟩ := h 1
  rw [one_smul] at hu
  obtain ⟨M,hm,hc⟩ := cubic hu.smooth hu.base (isCompact_closedBall 0 R)
  exact ⟨u,M,hu.small,hm,hc⟩

end SingleControl.Bracket
