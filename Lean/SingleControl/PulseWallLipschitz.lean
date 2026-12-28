module

public import SingleControl.PulseDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lipschitz control from every point of the frontier
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ K C : ℝ} {A E : Set Plane} {ψ p : Plane → ℝ} {f : Frame L}

structure GradientData (A : Set Plane) (ψ : Plane → ℝ) (ρ C : ℝ) : Prop where
  compact : IsCompact A
  regular : ContDiff ℝ 2 ψ
  pos : 0 < ρ
  nn : 0 ≤ C
  bound : ∀ x ∈ A, |ψ x| ≤ C*ρ
  source : ∀ x ∈ interior A, |laplace ψ x| ≤ C/ρ
  wall : ∀ x ∈ A, ∀ y ∈ frontier A, |ψ x-ψ y| ≤ C*axisDist x y

lemma axisDist_nn (x y : Plane) : 0 ≤ axisDist x y := by unfold axisDist; positivity

lemma axisDist_swap (x y : Plane) : axisDist x y = axisDist y x := by
  unfold axisDist
  rw [abs_sub_comm x.1 y.1,abs_sub_comm x.2 y.2]

namespace Tube
variable (T : Tube f A E δ)
include T

theorem gradient_data (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ p ψ : Plane → ℝ,
    Envelope f A E δ ρ K p → Stream A p ψ → GradientData A ψ ρ C := by
  obtain ⟨B,hB,hb⟩ := T.potential K hK
  obtain ⟨M,hM,hm⟩ := T.near_wall K hK
  obtain ⟨c,hc,hd⟩ := T.depth_le
  have he : E ⊆ interior A := by rw [T.part]; exact subset_union_right
  obtain ⟨η,hη,hE⟩ := distances_from_frontier T.compact T.core he
  let C := max K (max B (M*c))
  have h₁ : K ≤ C := le_max_left _ _
  have h₂ : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : M*c ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := hK.trans h₁
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hm,Ioo_mem_nhdsGT hη] with ρ h1 h2 hρ
  intro p ψ hp hs
  have hu (x : Plane) (hx : x ∈ A) : |ψ x| ≤ C*ρ :=
    (h1 p ψ hp hs.twice hs.zero (fun x hx => by rw [hs.source x hx]) x hx).trans
      (mul_le_mul_of_nonneg_right h₂ hp.pos.le)
  refine ⟨T.compact,hs.regular,hp.pos,hC,hu,?_,?_⟩
  · intro x hx
    rw [hs.source x hx]
    exact (hp.uniform T hx).trans (div_le_div_of_nonneg_right h₁ hp.pos.le)
  · intro x hx y hy
    rw [hs.zero y hy,sub_zero]
    by_cases hi : x ∈ interior A
    · rw [T.part] at hi
      rcases hi with ⟨⟨s,d⟩,⟨hs₀,hd₀⟩,rfl⟩ | hh
      · have hs' := Ico_subset_Icc_self hs₀
        refine (h2 p ψ hp hs s hs' d hd₀).trans ?_
        refine (mul_le_mul_of_nonneg_left (hd _ hy s hs' d hd₀) hM).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₃ (axisDist_nn _ _)
      · exact (hu x hx).trans (mul_le_mul_of_nonneg_left
          (hρ.2.le.trans ((hE x hh y hy).trans (separation_le _ _))) hC)
    · have hf : x ∈ frontier A := by rw [T.compact.isClosed.frontier_eq]; exact ⟨hx,hi⟩
      rw [hs.zero x hf,abs_zero]
      exact mul_nonneg hC (axisDist_nn _ _)

end Tube
end SingleControl.Pulse.Cartesian
