module

public import PDE.Spaces.Sobolev.Variational.Spaces.ZeroBoundaryCoordinates

/-!
# Smooth approximation of the zero-trace gradient

Restrict the continuous Sobolev gradient to the dense family of interior
tests. Each component is the corresponding classical partial derivative
almost everywhere.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary
open Filter MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped Topology Sobolev

theorem atlas_graph {Ω : Set (EuclideanSpace ℝ (Fin 2))} (_ho : IsOpen Ω) (u : H¹₀(Ω)) :
    ∃ v : ℕ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict Ω),
      Tendsto v atTop (𝓝 (∇ (u : H¹(Ω)))) ∧
      ∀ n, ∃ q : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧
        HasCompactSupport q ∧ tsupport q ⊆ Ω ∧
        (fun x => WithLp.toLp 2 (fun i : Fin 2 => fderiv ℝ q x (EuclideanSpace.single i 1)))
          =ᵐ[volume.restrict Ω] ⇑(v n) := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_testFunctionToH10Linear u)
  refine ⟨fun n => gradientCLM (w n), gradientCLM.continuous.continuousAt.tendsto.comp ht, ?_⟩
  intro n
  obtain ⟨φ,hφ⟩ := hw n
  refine ⟨φ.1.toFun,φ.1.contDiff,φ.1.hasCompactSupport,φ.2,?_⟩
  dsimp only
  rw [← hφ]
  have hd (i : Fin 2) := derivCoordCLM_testFunction_apply_ae i φ
  filter_upwards [gradientCLM_apply_ae (testFunctionToH10 φ), eventually_all.mpr hd]
    with x hx hy
  exact PiLp.ext fun i => ((hx i).trans (hy i)).symm

end LocalizedBoundary
