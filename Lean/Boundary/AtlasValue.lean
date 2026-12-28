module
public import Boundary.AtlasGraph
public import Boundary.AtlasSolution
public import Boundary.BalanceContraction
public import Boundary.Change
public import Boundary.Interpolation

/-!
# Identifying the scalar Dirichlet solution in the two coordinate systems

The same interior approximants converge in both the scalar and gradient
coordinates. After pulling them back to the plane, uniqueness of the weak
gradient and the planar interpolation inequality identify the scalar
representative. The argument needs no bound on the domain.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.Spatial
open Filter MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev Topology

variable {Ω : Set Plane}

private def scalarPull (ho : IsOpen Ω) :
    Lp ℝ 2 (volume.restrict (region Ω)) →ₗᵢ[ℝ] Scalar Ω :=
  Lp.compMeasurePreservingₗᵢ ℝ vectorEquiv (coord_volume ho)

private theorem scalarPull_ae (ho : IsOpen Ω) (v : Lp ℝ 2 (volume.restrict (region Ω))) :
    ⇑(scalarPull ho v) =ᵐ[volume.restrict Ω] v ∘ vectorEquiv :=
  Lp.coeFn_compMeasurePreserving v (coord_volume ho)

private theorem pull_test (ho : IsOpen Ω) (φ : TestFunctionOn 2 (region Ω)) :
    ∃ q : TestSpace Ω, q.val = scalarPull ho (baseCoordCLM (testFunctionToH10 φ)) ∧
      testGrad Ω q = pull ho (gradientCLM (testFunctionToH10 φ)) := by
  let v := scalarPull ho (baseCoordCLM (testFunctionToH10 φ))
  have hr : Represents v (φ.1.toFun ∘ vectorEquiv) := by
    refine ⟨φ.1.contDiff.comp vectorEquiv.contDiff,
      φ.1.hasCompactSupport.comp_homeomorph vectorEquiv.toHomeomorph,support_test φ.2,?_⟩
    exact ((coord_volume ho).quasiMeasurePreserving.ae_eq_comp
      (baseCoordCLM_testFunction_apply_ae φ).symm).trans (scalarPull_ae ho _).symm
  let q : TestSpace Ω := ⟨v,_,hr⟩
  have he := (representative_represents q).unique hr
  refine ⟨q,rfl,?_⟩
  have hd (i : Fin 2) := derivCoordCLM_testFunction_apply_ae i φ
  have hg : euclidGrad φ.1.toFun =ᵐ[volume.restrict (region Ω)]
      ⇑(gradientCLM (testFunctionToH10 φ)) := by
    filter_upwards [gradientCLM_apply_ae (testFunctionToH10 φ), eventually_all.mpr hd]
      with x hx hy
    exact PiLp.ext fun i => ((hx i).trans (hy i)).symm
  apply Lp.ext
  refine (gradTest_ae Ω _ (representative_represents q).1
    (representative_represents q).2.1).trans ?_
  rw [he]
  refine EventuallyEq.trans ?_ (((coord_volume ho).quasiMeasurePreserving.ae_eq_comp hg).trans
    (pull_ae ho _).symm)
  exact Eventually.of_forall (pull_grad φ.1.contDiff)

private theorem pull_graph (ho : IsOpen Ω) (u : H¹₀(region Ω)) :
    DirichletGraph (scalarPull ho (baseCoordCLM u)) (pull ho (gradientCLM u)) := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_testFunctionToH10Linear u)
  have hd (n : ℕ) : ∃ q : TestSpace Ω, q.val = scalarPull ho (baseCoordCLM (w n)) ∧
      testGrad Ω q = pull ho (gradientCLM (w n)) := by
    obtain ⟨φ,hφ⟩ := hw n
    rw [← hφ]
    exact pull_test ho φ
  choose q hq hg using hd
  refine ⟨q,?_,?_⟩
  · exact (((scalarPull ho).continuous.tendsto _).comp
      ((baseCoordCLM.continuous.tendsto u).comp ht)).congr fun n => (hq n).symm
  · exact (((pull ho).continuous.tendsto _).comp
      ((gradientCLM.continuous.tendsto u).comp ht)).congr fun n => (hg n).symm

theorem DirichletGraph.value_unique {G : H Ω} {ψ φ : Scalar Ω}
    (hψ : DirichletGraph ψ G) (hφ : DirichletGraph φ G) : ψ = φ := by
  have hb := (hψ.sub hφ).bound
  have hz : eLpNorm ⇑(ψ - φ) 4 (volume.restrict Ω) = 0 :=
    le_antisymm (by simpa using hb) bot_le
  exact sub_eq_zero.mp (Lp.ext (((eLpNorm_eq_zero_iff (by norm_num)).mp hz).trans
    (Lp.coeFn_zero _ _ _).symm))

theorem atlas_value (ho : IsOpen Ω) {ω ψ : Scalar Ω} {G : H Ω}
    (hw : WeakPoisson ω ψ G) {u : H¹₀(region Ω)}
    (hu : dirichletForm u = loadFunctional (euclidLoad ho ω)) :
    ⇑ψ =ᵐ[volume.restrict Ω] (⇑(baseCoordCLM u) ∘ vectorEquiv) := by
  have eq : G = pull ho (gradientCLM u) :=
    pull_unique ho hw _ (atlas_test hu) (atlas_graph (region_open ho) u)
  have hv := hw.graph
  rw [eq] at hv
  rw [hv.value_unique (pull_graph ho u)]
  exact scalarPull_ae ho _

end LocalizedBoundary.Spatial
