module

public import Planar.InletProof.LineLimits

/-! # Continuous line representatives for Dirichlet test limits -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {z : Scalar Ω} {G : H Ω}

theorem coord_eq (q : Plane → ℝ) (i : Fin 2) (x : Plane) :
    gradient q x i = fderiv ℝ q x (axis i) := by
  fin_cases i <;> simp [gradient,axis]

theorem graph_lines (dom : Domain Ω Γ) (h : DirichletGraph z G) (i : Fin 2)
    {e : Plane → Plane} (he : MeasurePreserving e volume volume)
    (hc : Continuous e)
    (he' : ∀ x t : ℝ, HasDerivAt (fun s => e (x,s)) (axis i) t) :
    LineContinuous (Ω.indicator (⇑z) ∘ e) := by
  obtain ⟨s,hs,hg⟩ := h
  let f := fun n => representative Ω (s n)
  let d := fun n x => fderiv ℝ (f n) x (axis i)
  have hf := fun n => representative_spec dom.isOpen (s n)
  obtain ⟨hu,hi,h₁⟩ := extend_l1 dom (e := e) (f := f) hs (fun n => (hf n).2.2.2)
    (fun n => (hf n).2.2.1) he
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  let Q := P.compLpL 2 (volume.restrict Ω)
  have hd : ∀ n, d n =ᵐ[volume.restrict Ω] Q (testGrad Ω (s n)) := by
    intro n
    filter_upwards [P.coeFn_compLpL (testGrad Ω (s n)),
      gradTest_ae Ω _ (hf n).1 (hf n).2.1] with x hx hx'
    change testGrad Ω (s n) x = gradient (f n) x at hx'
    exact (coord_eq _ i x).symm.trans ((congrArg P hx'.symm).trans hx.symm)
  obtain ⟨hu',hi',h₂⟩ := extend_l1 dom ((Q.continuous.tendsto G).comp hg) hd
    (fun n => (tsupport_fderiv_apply_subset ℝ _).trans (hf n).2.2.1) he
  refine line_limit hu hu' hi hi' h₁ h₂ ?_ ?_
  · intro n
    exact (((hf n).1.continuous_fderiv (by simp)).clm_apply continuous_const).comp hc
  · intro n x t
    exact ((hf n).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (he' x t)

theorem graph_vertical (dom : Domain Ω Γ) (h : DirichletGraph z G) :
    LineContinuous (Ω.indicator (⇑z)) :=
  graph_lines dom h 1 (MeasurePreserving.id volume) continuous_id
    (fun x t => (hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

theorem graph_horizontal (dom : Domain Ω Γ) (h : DirichletGraph z G) :
    LineContinuous (Ω.indicator (⇑z) ∘ Prod.swap) :=
  graph_lines dom h 0 Measure.measurePreserving_swap continuous_swap
    (fun x t => (hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

end Planar.InletProof
