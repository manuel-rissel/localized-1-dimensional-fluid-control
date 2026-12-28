module

public import SingleControl.PulseTrain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform physical packet bounds throughout a pulse

The comparison in the collar and the estimate on the inner core
hold at every time of the slot. We collect them for use with the
physical mass and potential estimates.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ e K : ℝ} {A E : Set Plane} {ξ : Plane → ℝ} {f : Frame L}
  {Y : Plane → Plane} {a b : ℝ → ℝ}

structure Envelope (f : Frame L) (A E : Set Plane) (δ ρ K : ℝ) (p : Plane → ℝ) : Prop where
  pos : 0 < ρ
  nn : 0 ≤ K
  cont : ContinuousOn p A
  collar : ∀ s, ∀ d ∈ Icc 0 δ, |p (f.chart s d)| ≤ K * exp (-(d/ρ)) / ρ
  core : ∀ x ∈ E, |p x| ≤ K * exp (-(δ/ρ)) / ρ

namespace Tube
variable (T : Tube f A E δ)
include T

theorem envelopes (p : Profiles b a (f.flux Y) L) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ ∈ Ioo 0 δ, ∀ e : ℝ, ∀ u : Flow,
    ClassicalFlow A Y b e ρ u → BoundaryData f u a b e ρ →
    ∀ t ∈ Icc (e-ρ^2) e, Envelope f A E δ ρ K (u t) := by
  obtain ⟨B,hB,ha,hb,hab,h⟩ := f.common_bound T.depth hY T.regular p
  let K := 2*(B+B^2)*exp (B+B^2+1)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,fun ρ hρ e u hu hw t ht => ⟨hρ.1,hK,?_,?_,?_⟩⟩
  · exact hu.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)
  · intro s d hd
    have hs := T.slot hu hw hρ.1 hB hab hY h
    have hp := (hs.packet hρ.1 (hρ.2.le.trans T.small) hB ha hb).passive f.length
    have h₁ := hρ.1
    have ht' : phase e ρ t ∈ Icc (0:ℝ) 1 := by
      unfold phase
      constructor <;> field_simp <;> linarith [ht.1,ht.2]
    have he := hp.decay ht' s (div_nonneg hd.1 h₁.le)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd.2 h₁.le) (by norm_num))
    have hc : clock e ρ (phase e ρ t) = t := by unfold clock phase; field_simp; ring
    rw [scaled,hc,mul_div_cancel₀ d h₁.ne',Frame.pull,abs_mul,abs_of_pos h₁,mul_comm ρ] at he
    exact (le_div_iff₀ h₁).mpr he
  · exact fun _ hx => T.core_bound hu hw hρ hB ha hb hab hY h ht hx

end Tube

namespace Envelope
variable {p : Plane → ℝ} (h : Envelope f A E δ ρ K p)
include h

lemma uniform (T : Tube f A E δ) {x : Plane} (hx : x ∈ interior A) :
    |p x| ≤ K/ρ := by
  rw [T.part] at hx
  rcases hx with ⟨⟨s,d⟩,⟨_,hd⟩,rfl⟩ | he
  · exact (h.collar s d (Ioo_subset_Icc_self hd)).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right h.nn (exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg hd.1.le h.pos.le)))) h.pos.le)
  · exact (h.core _ he).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right h.nn (exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg T.depth.le h.pos.le)))) h.pos.le)

lemma core_quadratic (hδ : 0 < δ) {x : Plane} (hx : x ∈ E) :
    |p x| ≤ (4*K/δ^2)*ρ := by
  have hρ := h.pos
  have hK := h.nn
  have h₁ : (δ/ρ)^2 ≤ 4 * exp (δ/ρ) := by
    have h₂ := add_one_le_exp (δ/ρ/2)
    rw [show exp (δ/ρ) = exp (δ/ρ/2)^2 by rw [sq,← exp_add]; congr 1; ring]
    nlinarith [div_pos hδ hρ]
  refine (h.core x hx).trans ?_
  rw [exp_neg]
  field_simp at h₁ ⊢
  nlinarith [mul_le_mul_of_nonneg_left h₁ hK]

end Envelope
end SingleControl.Pulse.Cartesian
