module
public import SingleControl.ConeAnnihilator
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Analysis.Normed.Group.Quotient

/-! # The norm of a functional on the tangential trace quotient -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}


private theorem norm_quotient {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (S : Submodule ℝ J) (L : J →L[ℝ] ℝ) (G : (J ⧸ S) →L[ℝ] ℝ)
    (hL : ∀ j : J, L j = G (Submodule.Quotient.mk j)) :
    ‖G‖ = ‖L‖ := by
  refine le_antisymm (G.opNorm_le_bound L.opNorm_nonneg ?_)
    (L.opNorm_le_bound G.opNorm_nonneg ?_)
  · intro x
    apply le_of_forall_pos_le_add
    intro ε hε
    have hp : 0 < ‖L‖ + 1 := by positivity
    obtain ⟨m,rfl,hm⟩ := Submodule.Quotient.norm_mk_lt x (div_pos hε hp)
    rw [← hL]
    refine (L.le_opNorm m).trans
      ((mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)).trans ?_)
    rw [mul_add]
    refine add_le_add le_rfl ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (div_pos hε hp).le).trans (mul_div_cancel₀ ε hp.ne').le
  · intro m
    rw [hL]
    exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (Submodule.Quotient.norm_mk_le S m) G.opNorm_nonneg)

def vanishing (Ω : Set Plane) : Set (H1 Ω) :=
  {j | ∃ q : Plane → Vec, ContDiff ℝ ∞ q ∧
    ⇑(j.val 0) =ᵐ[volume.restrict Ω] q ∧ ZeroTau Ω q}

/-- Closure in H¹ of the span of all smooth fields with zero
tangential component on the boundary. -/
def kernelTau (Ω : Set Plane) : Submodule ℝ (H1 Ω) :=
  (Submodule.span ℝ (vanishing Ω)).topologicalClosure

theorem wall_iff (g : H1 Ω →L[ℝ] ℝ) :
    g ∈ Wall Ω ↔ kernelTau Ω ≤ g.ker := by
  constructor
  · intro hg
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) g.isClosed_ker
    rintro j ⟨q,hq,he,hz⟩
    exact hg j q hq he hz
  · intro hg j q hq he hz
    exact hg ((Submodule.span ℝ (vanishing Ω)).le_topologicalClosure
      (Submodule.subset_span (show j ∈ vanishing Ω from ⟨q,hq,he,hz⟩)))

theorem trace_dual (g : H1 Ω →L[ℝ] ℝ) :
    g ∈ Wall Ω ↔ ∃ G : (H1 Ω ⧸ kernelTau Ω) →L[ℝ] ℝ,
      ‖G‖ = ‖g‖ ∧ ∀ j, g j = G (Submodule.Quotient.mk j) := by
  rw [wall_iff]
  constructor
  · intro h
    exact ⟨(kernelTau Ω).liftQL g h,norm_quotient _ _ _ (fun _ => rfl),fun _ => rfl⟩
  · rintro ⟨G,_,he⟩ j hj
    have hz : (Submodule.Quotient.mk j : H1 Ω ⧸ kernelTau Ω) = 0 :=
      Submodule.Quotient.mk_eq_zero _ |>.mpr hj
    exact (he j).trans ((congrArg G hz).trans G.map_zero)
end SingleControl.Cone.Rough
