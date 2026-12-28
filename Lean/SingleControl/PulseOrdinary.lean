module

public import SingleControl.PulsePacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# First normal moment of an ordinary passive pulse

The physical test incorporates the collar Jacobian in the depth coordinate.
Both the uniform comparison estimate and the exponential estimate required
by the normal rescaling argument are derived from the collar equation.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cylinder
open Set Real Filter Topology MeasureTheory

structure WallTest (ξ : ℝ → ℝ → ℝ) (n : ℝ → ℝ) (M : ℝ) : Prop where
  measurable : Measurable (Function.uncurry ξ)
  vanish : ∀ s, ξ s 0 = 0
  normal : ∀ s, HasDerivAt (ξ s) (-n s) 0
  linear : ∀ s, ∀ d : ℝ, 0 < d → |ξ s d| ≤ M*d

namespace Profiles
variable {b a r n : ℝ → ℝ} {L K δ M : ℝ} {ξ : ℝ → ℝ → ℝ} (p : Profiles b a r L)

theorem layers (hδ : 0 < δ) (hK : 0 ≤ K) (hx : WallTest ξ n M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ → Field,
      (∀ ρ ∈ Ioo 0 δ, Packet (w ρ) b a r (2*(δ/ρ)) L K ρ) →
      ∀ s, Layer (p.shape.cells (r s)) (a s) (n s) C M δ 1
        (fun ρ => amplitude δ w ρ s) (ξ s) := by
  obtain ⟨E,hE,he⟩ := p.comparison hδ hK
  let J := 2*K * exp (K+1)
  let C := max E J
  have hC : 0 ≤ C := hE.trans (le_max_left _ _)
  refine ⟨C,hC,fun w hw s => ?_⟩
  refine ⟨fun ρ _ =>
    (measurable_amplitude hδ (L := L) (fun ρ hρ => (hw ρ hρ).valid) ρ).comp
      (measurable_const.prodMk measurable_id),
    hx.measurable.comp (measurable_const.prodMk measurable_id),
    hx.vanish s,hx.normal s,hx.linear s,?_,?_⟩
  · intro ρ hρ hρ' d hd
    have hs : ρ ∈ Ioo 0 δ := ⟨hρ,hρ'⟩
    by_cases hd' : d ≤ δ
    · have hy := div_le_div_of_nonneg_right hd' hρ.le
      have h₁ := ((hw ρ hs).passive p.length).decay ⟨zero_le_one,le_rfl⟩ s
        (div_nonneg hd.le hρ.le) (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))
      have he' : |w ρ 1 s (d/ρ)| ≤ C * exp (-(d/ρ)) :=
        h₁.trans (mul_le_mul_of_nonneg_right (le_max_right E J) (exp_pos _).le)
      rw [amplitude,ite_eq_left (show ρ ∈ Ioo 0 δ ∧ d ∈ Ioc 0 δ from ⟨hs,hd,hd'⟩),
        abs_div,abs_of_pos hρ,neg_one_mul,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right he' hρ.le
    · rw [amplitude,ite_eq_right (fun h => hd' h.2.2),abs_zero]
      positivity
  · intro ρ hρ hρ' d hd hd'
    have hs : ρ ∈ Ioo 0 δ := ⟨hρ,hρ'⟩
    have hy := div_le_div_of_nonneg_right hd'.le hρ.le
    have h₁ := he ρ hρ (w ρ) (hw ρ hs) 1 ⟨zero_le_one,le_rfl⟩ s (d/ρ)
      ⟨div_nonneg hd.le hρ.le,hy⟩
    rw [amplitude,ite_eq_left (show ρ ∈ Ioo 0 δ ∧ d ∈ Ioc 0 δ from ⟨hs,hd,hd'.le⟩),
      div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos hρ]
    exact ((div_le_iff₀ hρ).2 (h₁.trans_eq (mul_comm ρ E))).trans (le_max_left _ _)

/-- The moment formula for an ordinary slot, integrated along arclength
on a finite wall segment or one full period. -/
theorem pairing {μ : Measure ℝ} [IsFiniteMeasure μ] (hδ : 0 < δ) (hK : 0 ≤ K)
    (hx : WallTest ξ n M) (w : ℝ → Field)
    (hw : ∀ ρ ∈ Ioo 0 δ, Packet (w ρ) b a r (2*(δ/ρ)) L K ρ) :
    Tendsto (fun ρ =>
      (∫ s, ∫ d in Ioi (0:ℝ), amplitude δ w ρ s d * ξ s d ∂volume ∂μ) / ρ)
      (𝓝[>] 0) (𝓝 (-(∫ s, a s * p.shape.M (r s) * n s ∂μ))) := by
  obtain ⟨C,_,he⟩ := p.layers hδ hK hx
  exact wall_pairing (fun s => p.shape.cells (r s)) hδ zero_lt_one
    (amplitude δ w) ξ (fun ρ _ => measurable_amplitude hδ (L := L)
      (fun ρ hρ => (hw ρ hρ).valid) ρ) hx.measurable (.of_forall (he w hw))

end Profiles
end SingleControl.Pulse.Cylinder
