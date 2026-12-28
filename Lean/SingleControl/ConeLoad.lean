module
public import SingleControl.ConeEnergy
public import SingleControl.ConeTime

/-! # Approximation of dual loads by body forces -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

theorem pair_dense {E H' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    (A : E →L[ℝ] H') (hA : Function.Injective A) : DenseRange (testPair A) := by
  have ha : DenseRange (ContinuousLinearMap.adjoint A) := by
    intro v
    change v ∈ (ContinuousLinearMap.adjoint A).range.topologicalClosure
    rw [← A.orthogonal_ker, LinearMap.ker_eq_bot.mpr hA, Submodule.bot_orthogonal_eq_top]
    trivial
  let e := InnerProductSpace.toDual ℝ E
  have he : DenseRange e := e.surjective.denseRange
  have h := he.comp ha e.continuous
  have h' : testPair A = e ∘ ContinuousLinearMap.adjoint A := by
    funext y
    apply ContinuousLinearMap.ext
    intro z
    exact (ContinuousLinearMap.adjoint_inner_right A z y).symm.trans (real_inner_comm _ _)
  rw [h']
  exact h

theorem lift_dense {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (A : E →L[ℝ] W) (hA : DenseRange A) : DenseRange (A.compLpL 2 ν) := by
  let D := (A.compLpL 2 ν).range.topologicalClosure
  intro f
  change f ∈ D
  refine Lp.induction (by norm_num : (2 : ENNReal) ≠ ⊤) (fun g => g ∈ D) ?_
    (fun _ _ _ _ _ hf hg => D.add_mem hf hg) (A.compLpL 2 ν).range.isClosed_topologicalClosure f
  intro c s hs hμ
  let L := Time.stamp (X := W) ν hs
  change L c ∈ closure (range (A.compLpL 2 ν))
  refine map_mem_closure L.continuous (hA c) ?_
  rintro _ ⟨x,rfl⟩
  let u := Time.stamp ν hs x
  refine ⟨u,?_⟩
  apply Lp.ext
  filter_upwards [A.coeFn_compLp u,Time.stamp_ae (ν := ν) hs x,
    Time.stamp_ae (ν := ν) hs (A x)] with t h h₁ h₂
  change A.compLp u t = Time.stamp ν hs (A x) t
  change u t = _ at h₁
  rw [h,h₁,h₂]
  by_cases ht : t ∈ s <;> simp [ht]

def lift {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : ℝ) (A : E →L[ℝ] W) :=
  A.compLpL 2 (time T)

def body (Ω : Set Plane) (T : ℝ) : Lp (H Ω) 2 (time T) →L[ℝ] Load Ω T :=
  lift T (testPair (val Ω))

theorem body_dense (h : Domain Ω Γ) : DenseRange (body Ω T) :=
  lift_dense (time T) (testPair (val Ω)) (pair_dense _ (val_injective h.isOpen))

end SingleControl.Cone.Rough
