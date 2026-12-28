module
public import SingleControl.ImpulseGeneralPulse

/-! # The spatial supremum estimate on the finite-dimensional drift space -/
@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough
open scoped ContDiff InnerProductSpace
variable {Ω Γ : Set Plane} {T M R : ℝ}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {L : W →ₗ[ℝ] H Ω}
local notation "μ" => volume.restrict Ω

def Regular (L : W →ₗ[ℝ] H Ω) : Prop :=
  ∀ v, ∃ f : Plane → Vec, ContinuousOn f (closure Ω) ∧ ⇑(L v) =ᵐ[μ] f

def Bound (L : W →ₗ[ℝ] H Ω) (M : ℝ) : Prop :=
  ∀ v, ∀ᵐ x ∂μ, ‖L v x‖ ≤ M * ‖v‖

theorem finite_bound (dom : Domain Ω Γ) (hl : Regular L) :
    ∃ M, 0 ≤ M ∧ Bound L M := by
  let e := Module.finBasis ℝ W
  choose f hf he using fun i => hl (e i)
  choose C hC using fun i => dom.bounded.isCompact_closure.exists_bound_of_continuousOn (hf i)
  let c (i) := (e.coord i).toContinuousLinearMap
  refine ⟨∑ i, ‖c i‖ * |C i|, Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (abs_nonneg _),?_⟩
  intro v
  have hs : L v = ∑ i, c i v • L (e i) := by
    have hp (i) : c i v = e.repr v i := by simp [c]
    simpa only [map_sum,map_smul,hp] using (congrArg L (e.sum_repr v)).symm
  have ha (i) : ∀ᵐ x ∂μ, ‖(c i v • L (e i) : H Ω) x‖ ≤ ‖c i‖ * |C i| * ‖v‖ := by
    filter_upwards [Lp.coeFn_smul (c i v) (L (e i)),he i,
      ae_restrict_mem dom.isOpen.measurableSet] with x hx hy hz
    rw [hx,Pi.smul_apply,hy,norm_smul,mul_right_comm]
    exact mul_le_mul ((c i).le_opNorm v)
      ((hC i x (subset_closure hz)).trans (le_abs_self _)) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [hs,Finset.sum_mul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i v • L (e i)),
    ae_all_iff.mpr ha] with x hx hy
  rw [hx,Finset.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hy i)

end SingleControl.ImpulseData

