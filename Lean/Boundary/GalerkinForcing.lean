module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.GalerkinStability

/-!
# A single external force for all Galerkin projections

Pass the given initial datum and time-dependent force through the adjoint
of the velocity embedding. The resulting mode equations pair directly with
the original data. Neither the energy nor the dissipation bound involves
a projection constant or a bound for the convection operator.
-/

@[expose] public section
noncomputable section
namespace FlowAnalysis.FiniteGalerkinODE.VariationalGalerkinSystem

open Set Metric MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {T : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (S : VariationalGalerkinSystem W) (j : W →ₗᵢ[ℝ] H) (x : H) (F : ℝ → H)

def projected : VariationalGalerkinProblem W where
  system := S
  initial := ContinuousLinearMap.adjoint j.toContinuousLinearMap x
  forcing := fun s => InnerProductSpace.toDual ℝ W
    (ContinuousLinearMap.adjoint j.toContinuousLinearMap (F s))

theorem projected_initial (w : W) :
    ⟪w,(S.projected j x F).initial⟫_ℝ = ⟪j w,x⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right j.toContinuousLinearMap w x

theorem projected_force (t : ℝ) (w : W) :
    (S.projected j x F).forcing t w = ⟪j w,F t⟫_ℝ := by
  unfold projected
  dsimp only
  rw [InnerProductSpace.toDual_apply_apply,real_inner_comm]
  exact ContinuousLinearMap.adjoint_inner_right j.toContinuousLinearMap w (F t)

theorem projected_initial_le : ‖(S.projected j x F).initial‖ ≤ ‖x‖ := by
  refine ((ContinuousLinearMap.adjoint j.toContinuousLinearMap).le_opNorm x).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) j.norm_toContinuousLinearMap_le

theorem projected_force_le (t : ℝ) : ‖(S.projected j x F).forcing t‖ ≤ ‖F t‖ := by
  unfold projected
  dsimp only
  rw [LinearIsometryEquiv.norm_map]
  exact S.projected_initial_le j (F t) F

theorem projected_memLp (hf : MemLp F 2 (volume.restrict (Icc 0 T))) :
    MemLp (S.projected j x F).forcing 2 (volume.restrict (Icc 0 T)) :=
  (hf.continuousLinearMap_comp (ContinuousLinearMap.adjoint j.toContinuousLinearMap)
    ).continuousLinearMap_comp
      (InnerProductSpace.toDual ℝ W).toContinuousLinearEquiv.toContinuousLinearMap

theorem projected_integral_le (hT : 0 ≤ T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) :
    (∫ s in (0:ℝ)..T, ‖(S.projected j x F).forcing s‖) ≤ ∫ s in (0:ℝ)..T, ‖F s‖ :=
  intervalIntegral.integral_mono hT
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((S.projected_memLp j x F hf).norm.integrable (by norm_num)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hf.norm.integrable (by norm_num)))
    (S.projected_force_le j x F)

theorem exists_projected (hT : 0 ≤ T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) :
    Nonempty ((S.projected j x F).EnergySolution T) :=
  (S.projected j x F).exists_energySolution hT (S.projected_memLp j x F hf)

theorem projected_test (u : (S.projected j x F).EnergySolution T) (w : W)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪j w,j (u.u t)⟫_ℝ = ⟪j w,x⟫_ℝ + ∫ s in (0:ℝ)..t,
      -S.diffusion (u.u s) w - S.convection (u.u s) (u.u s) w + ⟪j w,F s⟫_ℝ := by
  rw [j.inner_map_map]
  have h := u.test w ht
  simp only [projected_initial,projected_force] at h
  exact h

/-- The force in the energy balance is exactly the given ambient force. -/
theorem projected_balance (u : (S.projected j x F).EnergySolution T)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖j (u.u t)‖^2 + 2 * (∫ s in (0:ℝ)..t, S.diffusion (u.u s) (u.u s)) =
      ‖j (u.u 0)‖^2 + 2 * (∫ s in (0:ℝ)..t, ⟪j (u.u s),F s⟫_ℝ) := by
  rw [j.norm_map,j.norm_map,u.initial]
  have h := u.balance t ht
  simp only [projected_force] at h
  exact h

theorem projected_bound (hT : 0 ≤ T) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (u : (S.projected j x F).EnergySolution T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖j (u.u t)‖ ≤ ‖x‖ + 2 * (∫ s in (0:ℝ)..T, ‖F s‖) := by
  rw [j.norm_map]
  exact (u.energy_bounds hT (S.projected_memLp j x F hf) (S.projected_initial_le j x F)
    (S.projected_integral_le j x F hT hf)).1 t ht

theorem projected_dissipation {V : Type*} [NormedAddCommGroup V]
    (hT : 0 ≤ T) (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (u : (S.projected j x F).EnergySolution T) {ν : ℝ} (hν : 0 < ν)
    (Z : Lp V 2 (volume.restrict (Icc 0 T)))
    (hZ : ∀ᵐ t ∂volume.restrict (Icc 0 T), S.diffusion (u.u t) (u.u t) = ν * ‖Z t‖^2) :
    let M := ∫ s in (0:ℝ)..T, ‖F s‖
    ‖Z‖ ≤ √((‖x‖^2/2 + M * (‖x‖ + 2*M))/ν) :=
  u.dissipation_L2 hT (S.projected_memLp j x F hf) (S.projected_initial_le j x F)
    (S.projected_integral_le j x F hT hf) hν Z hZ

/-- Choosing a different representative of the physical L² force does
not change the velocity at any time, including the terminal time. -/
theorem projected_eqOn {G : ℝ → H} (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (he : F =ᵐ[volume.restrict (Icc 0 T)] G)
    (u : (S.projected j x F).EnergySolution T)
    (v : (S.projected j x G).EnergySolution T) : EqOn u.u v.u (Icc 0 T) := by
  apply u.eqOn_of_ae_eq v rfl rfl (S.projected_memLp j x F hf)
  filter_upwards [he] with t ht
  ext w
  rw [projected_force,projected_force,ht]

end FlowAnalysis.FiniteGalerkinODE.VariationalGalerkinSystem
