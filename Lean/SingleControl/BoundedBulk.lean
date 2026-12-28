module
public import SingleControl.LastCutSegment
public import Boundary.PathComparison
public import Boundary.WallBound
import Mathlib.Tactic.Abel

/-! # Energy and bounded data along the comparison paths -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ E A : Set Plane} {b ν δ κ B M ε : ℝ} {F : ℝ → H Ω}
  {D : Drift Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω} {f g : Plane → ℝ} {x u : Scalar Ω}
local notation "μ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) 1)


def Tracks (E : Set Plane) (x : Scalar Ω) (f : Plane → ℝ) (B M ε : ℝ) : Prop :=
  ∃ u : Scalar Ω, ‖x - u‖ ≤ B ∧ (∀ᵐ y ∂μ, |u y| ≤ M) ∧
    ∀ᵐ y ∂μ, y ∈ E → |u y - f y| ≤ ε

theorem bulk (dom : Domain Ω Γ)
    (hν : 0 < ν) (hδ : 0 < δ) (hb : 0 ≤ b-δ*1) (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hz : WeakDirichlet ν b 1 δ F D z G) (u : Scalar Ω) :
    ∃ p W, WallPath (δ*ν) 1 D p W (fun _ _ => 0) ∧ p 0 = u ∧
      ‖z 1 - p 1‖ ≤ ‖z 0 - u‖ + Real.sqrt (Cut.tail ν b δ F) := by
  have hforce := fastTime_memLp hδ zero_le_one hb le_rfl hf
  obtain ⟨v,V,hv,hi⟩ := dom.drift_solution hν zero_lt_one hδ F hforce D hz.bound hz.drift 0
  have hend : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hv' : ‖v 1‖ ≤ Real.sqrt (Cut.tail ν b δ F) :=
    Real.le_sqrt_of_sq_le ((hv.parabolic hforce).energy.force_only hi hν hδ hb le_rfl hf hend)
  have hzero : MemLp (fun _ : ℝ => (0 : H Ω)) 2 τ := memLp_const _
  obtain ⟨p,W,hp,hu⟩ := dom.drift_solution (b := b) hν zero_lt_one hδ 0 hzero D hz.bound hz.drift u
  have h : ‖z 1 - v 1 - p 1‖ ≤ ‖z 0 - u‖ := by
    simpa only [Pi.sub_apply,hi,sub_zero,hu] using
      (hz.sub hv hforce).contraction hp hzero hν hδ hend
  refine ⟨p,W,hp.wall,hu,?_⟩
  calc
    _ = ‖(z 1 - v 1 - p 1) + v 1‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h hv')

end SingleControl.Reversal
