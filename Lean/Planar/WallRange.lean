module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallIntegral
public import Planar.WallTests

/-!
# Attaining every wall moment under finite constraints

The only density hypothesis below concerns the linear trace.
The selection of localized test spaces, continuity of the quadratic
integral, separation of the normal traces and finite-codimension argument
are internal to this proof of the implication from linear trace density to the constrained quadratic range.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory

variable {S Y : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {μ : Measure S} [IsFiniteMeasure μ] [NullSingletonClass μ] [μ.IsOpenPosMeasure]

theorem local_wall_tests (b : C(S,Y)) : LocalTraceTests (wallQ (μ := μ) b) (range b) := by
  rintro _ ⟨x,rfl⟩ ε hε n
  have ho : IsOpen {z | ‖b x - b z‖ < ε/2} :=
    isOpen_lt (continuous_const.sub b.continuous).norm continuous_const
  have hn : {z | ‖b x - b z‖ < ε/2}.Nonempty := ⟨x,by simp [half_pos hε]⟩
  obtain ⟨J,hJ,hU⟩ := arc_tests μ ho hn n
  refine ⟨J,hJ,?_⟩
  intro f hf h1
  exact lt_of_le_of_lt (wallQ_near b x (half_pos hε) f h1 (hU f hf)) (half_lt_self hε)

theorem wall_range [Nonempty S]
    {V D : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    (b : C(S,Y)) (h0 : (∫ x, b x ∂μ) = 0) (hspan : Submodule.span ℝ (range b) = ⊤)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] Y) (τ : V →ₗ[ℝ] Lp ℝ 2 μ) (O : Lp ℝ 2 μ →ₗ[ℝ] D)
    (hd : LinearMap.ker O ≤ (LinearMap.range τ).topologicalClosure)
    (he : ∀ v, Q v v = ∫ x, (τ v x)^2 • b x ∂μ)
    (U : Submodule ℝ V) [FiniteDimensional ℝ (V ⧸ U)] (y : Y) :
    ∃ v ∈ U, Q v v = y :=
  range_of_local_tests Q τ O hd (wallQ_continuous b) he (local_wall_tests b)
    (Set.range_nonempty b) (wall_detects b h0 hspan) U y

end Planar.Interior
