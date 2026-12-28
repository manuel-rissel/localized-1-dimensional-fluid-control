module
public import SingleControl.OrbitDifferenceBoundedReturn
import Mathlib.Tactic.Abel

/-! # The bounded-domain source after subtracting a time translate -/

@[expose] public noncomputable section
namespace SingleControl.OrbitDifference
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

def BoundedShift (dom : Domain Ω Γ) (E : Submodule ℝ (X Ω)) (Y : Motion Ω) (s : ℝ) : Prop :=
  ∀ t, convection dom (Y.q (t-s)-Y.q t) ∈ E

theorem shifted_residual (hy : Entire dom Y D) (s t : ℝ) :
    defect 0 (Y.q t) (Y.q (t-s)) (Y.r (t-s)) =
      Y.r t - (D.1+D.1) + selfAdvection (Y.q (t-s)-Y.q t) := by
  rw [selfAdvection_sub,defect_zero,(hy _).2,(hy t).2]
  abel

theorem shifted_error (hy : Entire dom Y D) (s : ℝ)
    (hb : b ≠ 0) (t : ℝ) :
    defect 0 (Y.q t) ((variation Y s b).q t) ((variation Y s b).r t) + (D+D).1 =
      errorAt Y s b t + selfAdvection (Y.q (t-s)-Y.q t) := by
  let Q := b⁻¹ • (Y.q (t+b) - Y.q t)
  let r := b⁻¹ • (Y.r (t+b) - Y.r t)
  have he : Y.r (t+b) - Y.r t = -selfAdvection (Y.q (t+b)) - -selfAdvection (Y.q t) := by
    rw [(hy _).2,(hy t).2]
    abel
  have hr : defect 0 (Y.q t) Q r = (Y.q (t+b) - Y.q t).2.2.1 (average Y b t) := by
    unfold Q r
    rw [hom_smul,he,difference_equation,← average_eq Y hb]
    exact (map_smul (Y.q (t+b)-Y.q t).2.2.1 b⁻¹ ((Y.q (t+b)).1 - (Y.q t).1)).symm
  have he' (P : Data Ω) (d e : Scalar Ω) :
      defect 0 (Y.q t) P (d+e) = defect 0 (Y.q t) P d - e := by
    rw [defect_zero,defect_zero,sub_add_eq_sub_sub]
  change defect 0 (Y.q t) (Y.q (t-s) + (t-s) • Q) (Y.r (t-s) + ((t-s) • r +
    b⁻¹ • ((Y.q (t+b)).1 - (Y.q t).1))) + (D.1+D.1) = _
  rw [average_eq Y hb,← add_assoc (Y.r (t-s)),he',defect_add_smul,shifted_residual hy s,hr,errorAt]
  abel


theorem shifted_correctable (hy : Entire dom Y D) (hs : BoundedShift dom E Y s)
    (hd : D ∈ valid dom) (he : state dom D ∈ E) (hb : b ≠ 0)
    (hr : ∀ t ∈ Icc s S, ‖errorAt Y s b t‖ < ε) :
    Correctable dom E Y (variation Y s b) s S ε := by
  intro t ht
  have hv := (valid dom).sub_mem (hy (t-s)).1 (hy t).1
  obtain ⟨C,hc,hC⟩ := valid_advection hv hv
  change C.1 = selfAdvection (Y.q (t-s)-Y.q t) at hC
  refine ⟨hy.variation _ _ _,D+D-C,(valid dom).sub_mem ((valid dom).add_mem hd hd) hc,?_,?_⟩
  · rw [state,Prod.fst_sub,Prod.fst_add,map_sub,map_add,hC]
    exact E.sub_mem (E.add_mem he he) (hs t)
  rw [Prod.fst_sub,← add_sub_assoc,shifted_error hy s hb t,hC,add_sub_cancel_right]
  exact hr _ ht

end SingleControl.OrbitDifference
