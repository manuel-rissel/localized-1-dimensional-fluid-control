module

public import PDE.Elliptic.Variational.PrincipalForms
public import PDE.Analysis.Variational.LaxMilgram

/-!
# The weak Dirichlet problem on a bounded planar domain

Apply the coercive solution operator to the L² load. The graph-space
coordinates of an interior test function agree almost everywhere with
its classical partial derivatives.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary
open Filter MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE.Analysis.Variational
open scoped Sobolev InnerProductSpace

theorem atlas_solution {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (_ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∃ u : H¹₀(Ω), dirichletForm u = loadFunctional f := by
  have hc := dirichletForm_isCoercive (n := 2) (by norm_num) hb
  refine ⟨solve dirichletForm hc (loadFunctional f),?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact solve.isWeakSolution (V := H¹₀(Ω)) dirichletForm hc (loadFunctional f) v

theorem atlas_test {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {f : Lp ℝ 2 (volume.restrict Ω)} {u : H¹₀(Ω)}
    (h : dirichletForm u = loadFunctional f)
    (q : EuclideanSpace ℝ (Fin 2) → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (k : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    (∫ x in Ω, ⟪WithLp.toLp 2 (fun i : Fin 2 => fderiv ℝ q x (EuclideanSpace.single i 1)),
      (∇ (u : H¹(Ω))) x⟫_ℝ) = ∫ x in Ω, q x * f x := by
  let φ : TestFunctionOn 2 Ω := ⟨⟨q,hq,k,Set.subset_univ _⟩,hs⟩
  have hg : (fun x => WithLp.toLp 2 (fun i : Fin 2 => fderiv ℝ q x (EuclideanSpace.single i 1)))
      =ᵐ[volume.restrict Ω] ⇑(∇ (testFunctionToH10 φ : H¹(Ω))) := by
    have hd (i : Fin 2) := derivCoordCLM_testFunction_apply_ae i φ
    filter_upwards [gradientCLM_apply_ae (testFunctionToH10 φ), eventually_all.mpr hd]
      with x hx hy
    exact PiLp.ext fun i => ((hx i).trans (hy i)).symm
  calc
    _ = dirichletForm (testFunctionToH10 φ) u := by
      rw [dirichletForm_eq_integral_gradient]
      exact integral_congr_ae (hg.mono fun x hx => congrArg
        (fun v => inner ℝ v ((∇ (u : H¹(Ω))) x)) hx)
    _ = loadFunctional f (testFunctionToH10 φ) := by rw [dirichletForm_symm,h]
    _ = _ := by
      rw [loadFunctional_apply,inner_base_testFunction_eq_integral]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm (f x) (q x))

end LocalizedBoundary
