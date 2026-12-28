module
public import SingleControl.PulseRestartOrdered
public import SingleControl.PulseJumpEnergy
public import Mathlib.Data.Finset.Sort

/-! # Reindexing the restarted solution by the physical slots -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall SingleControl.Mesh
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {v : H1 Ω} {s : Switched.Stream}
  {a b T K C : ℝ} {l : VelocityInterpolation Ω K} {D : Load Ω T}
  {F : ℝ → H Ω} {α : ℝ → ℝ} {g : ℝ → Plane → ℝ}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {x y : Scalar Ω} {n : ℕ}


variable {ι : Type} [Fintype ι] {w : ℝ → Scalar Ω} {τ m : ι → ℝ}
  {Q : ι → Scalar Ω → Scalar Ω} {r : ι → Scalar Ω}

theorem chronology (h : Function.Injective τ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, StrictMono (τ ∘ e) := by
  let _ := LinearOrder.lift' τ h
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  exact ⟨e.toEquiv,fun _ _ hij => e.strictMono hij⟩

theorem reindex (e : Fin n ≃ ι)
    (ht : Function.Injective τ) (hp : ∀ i, 0 < τ i)
    (b : Balance l D M 0 (jet dom w) (value dom w) (recover dom x) (recover dom y)
      (τ ∘ e) (kick dom (Q ∘ e) (r ∘ e))) :
    JumpLaw T (jet dom w) (rate l D M (jet dom w)) (value dom w) τ (kick dom Q r) := by
  refine ⟨b.graph,b.load,hp,ht,b.tangent,?_,b.agrees,?_⟩
  · exact fun i => (Solenoidal Ω).sub_mem (tangent dom (Q i (r i))).property
      (tangent dom (r i)).property
  intro t h z
  rw [b.equation _ h,b.start,arrived,Finset.sum_filter]
  rw [← Equiv.sum_comp e (fun i => if τ i ≤ t then ⟪val Ω z,kick dom Q r i⟫_ℝ else 0)]
  rw [add_comm (⟪val Ω z,recover dom x⟫_ℝ),add_assoc]
  rfl

/-- Finite nonlinear evolution at viscosity one, for arbitrary transport maps,
smooth wall traces and square-integrable body force. Each jump acts on the
entire left vorticity. The returned field takes the right value. -/
theorem Data.evolve (d : Data dom s v T F α g D M) (l : VelocityInterpolation Ω K)
    (hT : 0 < T) (ht : Function.Injective τ)
    (hi : ∀ i, 0 ≤ m i ∧ m i < τ i ∧ τ i < T)
    (hj : ∀ i j, τ i < τ j → τ i ≤ m j)
    (Q : ι → Scalar Ω → Scalar Ω) (x : Scalar Ω) :
    ∃ w r, w 0 = x ∧
      JumpLaw T (jet dom w) (rate l D M (jet dom w)) (value dom w) τ (kick dom Q r) ∧
      ∀ i, Link dom s F α g w 0 (m i) (τ i) (r i) (Q i) := by
  obtain ⟨e,h⟩ := chronology ht
  obtain ⟨w,u,y,hw,b,hu⟩ := d.ordered l (τ ∘ e) (m ∘ e) (Q ∘ e)
    le_rfl hT h (fun i => hi _) (fun i j hij => hj _ _ (h hij)) x
  refine ⟨w,u ∘ e.symm,hw,?_,?_⟩
  · apply reindex (x := x) (y := y) e ht (fun i => (hi i).1.trans_lt (hi i).2.1)
    simpa only [Function.comp_assoc,e.symm_comp_self,Function.comp_id] using b
  intro i
  simpa only [Function.comp_apply,e.apply_symm_apply] using hu (e.symm i)

end SingleControl.PulseRestart
