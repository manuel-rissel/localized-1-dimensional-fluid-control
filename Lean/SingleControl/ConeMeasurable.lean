module
public import SingleControl.ConeDrift

/-! # A multiplication operator for strongly measurable families -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 480000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}


variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {A : ℝ → E →L[ℝ] J}

private theorem simple_apply (ha : ∀ e, AEStronglyMeasurable (fun t => A t e) (time T))
    (u : SimpleFunc ℝ E) : AEStronglyMeasurable (fun t => A t (u t)) (time T) := by
  classical
  let F (e : E) := (⇑u ⁻¹' {e}).indicator (fun t => A t e)
  have hf : AEStronglyMeasurable (fun t => ∑ e ∈ u.range, F e t) (time T) :=
    Finset.aestronglyMeasurable_fun_sum _ fun e _ =>
      (ha e).indicator (u.measurableSet_fiber e)
  apply hf.congr
  filter_upwards with t
  rw [Finset.sum_eq_single_of_mem (u t) (u.mem_range_self t)]
  · exact indicator_of_mem (by simp : t ∈ ⇑u ⁻¹' {u t}) _
  · intro e _ he
    exact indicator_of_notMem (by simpa using Ne.symm he : t ∉ ⇑u ⁻¹' {e}) _

theorem orbit_apply (ha : ∀ e, AEStronglyMeasurable (fun t => A t e) (time T))
    (u : Lp E 2 (time T)) : AEStronglyMeasurable (fun t => A t (u t)) (time T) := by
  have hu := Lp.stronglyMeasurable u
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => simple_apply ha (hu.approx n))
  exact Eventually.of_forall fun t => ((A t).continuous.tendsto _).comp (hu.tendsto_approx t)

/-- Uniformly bounded operators with measurable orbits act on L²
trajectories. Measurability in operator norm is not needed. -/
theorem time_multiplier (ha : ∀ e, AEStronglyMeasurable (fun t => A t e) (time T))
    (hb : ∀ᵐ t ∂time T, ∀ e, ‖A t e‖ ≤ M * ‖e‖) :
    ∃ L : Lp E 2 (time T) →L[ℝ] Lp J 2 (time T),
      ∀ u, ⇑(L u) =ᵐ[time T] fun t => A t (u t) := by
  have hm (u : Lp E 2 (time T)) : MemLp (fun t => A t (u t)) 2 (time T) :=
    MemLp.of_le_mul (c := M) (Lp.memLp u) (orbit_apply ha u) (hb.mono fun _ h => h _)
  let L (u : Lp E 2 (time T)) := (hm u).toLp _
  have hl (u) : ⇑(L u) =ᵐ[time T] fun t => A t (u t) := (hm u).coeFn_toLp
  let F : Lp E 2 (time T) →ₗ[ℝ] Lp J 2 (time T) :=
    { toFun := L
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hl (u+v),hl u,hl v,Lp.coeFn_add u v,Lp.coeFn_add (L u) (L v)]
          with t h₁ h₂ h₃ h₄ h₅
        rw [h₁,h₄,Pi.add_apply,map_add,h₅,Pi.add_apply,h₂,h₃]
      map_smul' := by
        intro r u
        apply Lp.ext
        change ⇑(L (r • u)) =ᵐ[time T] ⇑(r • L u)
        filter_upwards [hl (r • u),hl u,Lp.coeFn_smul r u,Lp.coeFn_smul r (L u)]
          with t h₁ h₂ h₃ h₄
        rw [h₁,h₃,Pi.smul_apply,map_smul,h₄,Pi.smul_apply,h₂] }
  refine ⟨F.mkContinuous M ?_,hl⟩
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hl u,hb] with t he h
  exact (congrArg norm he).trans_le (h _)
end SingleControl.Cone.Rough
