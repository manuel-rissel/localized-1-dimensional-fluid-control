module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.SmoothReturn.Sampling

/-! # The residual of a partial sum is its last coupling term -/

@[expose] public noncomputable section
namespace Planar.Interior.SmoothReturn
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
local notation "μΩ" => volume.restrict Ω
variable {r t s S : ℝ} {x y z : Plane} {ρ g f : Plane → ℝ} {u v : Plane → Plane}
  {D A B : Set Plane} {dom : Domain Ω Γ}

variable {w ξ : ℝ → Plane → ℝ} {U : ℝ → Plane → Plane}
  {n : ℕ} {a b C : ℝ}

open SmoothFlow
variable {Z : VectorField (ℝ × Plane)} {Y : Motion Ω} {W : Data Ω}

def plus (P Q : Motion Ω) : Motion Ω where
  q t := P.q t + Q.q t
  r t := P.r t + Q.r t
  cont := P.cont.add Q.cont
  slope := P.slope.add Q.slope
  deriv t := (P.deriv t).add (Q.deriv t)

theorem defect_plus (P Q : Motion Ω) (Y : Motion Ω) (t : ℝ) :
    defect 0 (Y.q t) ((plus P Q).q t) ((plus P Q).r t) =
      defect 0 (Y.q t) (P.q t) (P.r t) + defect 0 (Y.q t) (Q.q t) (Q.r t) := by
  simp only [plus,defect,linearized,Prod.fst_add,Prod.snd_add,
    add_apply,map_add,zero_smul]
  abel

theorem defect_last {P : Motion Ω} {b : Scalar Ω}
    (h : P.r t + (P.q t).2.2.1 (Y.q t).1 = b) :
    defect 0 (Y.q t) (P.q t) (P.r t) = -((Y.q t).2.2.1 (P.q t).1) - b := by
  rw [defect,linearized,zero_smul,← h]
  abel

namespace Run

variable (R : Run dom Y s S)

/-- Cancellation in the linearised Euler equation leaves exactly the
unpropagated last term of the finite sum. -/
theorem partial_motion (n : ℕ) :
    ∃ V : Motion Ω, ∀ t ∈ Icc s S, V.q t ∈ Passage.valid dom ∧
      (V.q t).1 = ∑ i ∈ Finset.range (n+1), (R.term i).atTime dom t ∧
      defect 0 (Y.q t) (V.q t) (V.r t) = -((Y.q t).2.2.1 ((R.term n).atTime dom t)) := by
  induction n with
  | zero =>
    obtain ⟨V,hv⟩ := R.first_motion
    refine ⟨V,fun t ht => ⟨(hv t ht).1,?_,?_⟩⟩
    · simpa using (hv t ht).2.1
    · rw [defect_last (hv t ht).2.2,(hv t ht).2.1,sub_zero]
  | succ n ih =>
    obtain ⟨P,hp⟩ := ih
    obtain ⟨Q,hq⟩ := R.next_motion n
    refine ⟨plus P Q,fun t ht => ⟨(Passage.valid dom).add_mem (hp t ht).1 (hq t ht).1,?_,?_⟩⟩
    · change (P.q t).1 + (Q.q t).1 = _
      rw [(hp t ht).2.1,(hq t ht).2.1,Finset.sum_range_succ _ (n+1)]
    · rw [defect_plus,(hp t ht).2.2,defect_last (hq t ht).2.2,(hq t ht).2.1]
      abel

theorem starts (n : ℕ) : (∑ i ∈ Finset.range (n+1), (R.term i).atTime dom s) =
    value dom R.smooth.continuous := by
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · apply Lp.ext
    refine (value_ae dom ((R.term 0).slice s).continuous).trans ?_
    exact (EventuallyEq.of_eq (funext R.term_initial)).trans (value_ae dom R.smooth.continuous).symm
  · rintro (_|i) _ hi
    · contradiction
    apply Lp.ext
    refine (value_ae dom ((R.term (i+1)).slice s).continuous).trans ?_
    exact (EventuallyEq.of_eq (show (R.term (i+1)).f s = 0 from
      funext (R.term_later i))).trans (Lp.coeFn_zero ..).symm

end Run

end Planar.Interior.SmoothReturn
