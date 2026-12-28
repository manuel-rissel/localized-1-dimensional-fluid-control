module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionFiniteOrder
public import ControlFoundations.DistributionScalarGroup

/-!
# The transposed group on periodic distributions

For each real t, the action of a scalar functional ψ on U(t)q defines
a distribution of finite order. The time derivative is computed by
freezing the transposed functional at t and differentiating the smooth
trajectory launched at time t. This proves the transpose equation at
every signed time.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionAction

open Set FlowAnalysis PhysicalPhaseSpace RealSmoothSobolev TorusSobolev
open AdjointScalar DistributionTranspose DistributionSigned DistributionScalarGroup
open LinearizedVorticityOperator

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

variable (m : ℕ) (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (L : Sobolev (m:ℝ) →L[ℝ] ℝ)

/-- Identification of the normalized path with the transposed group. -/
theorem transpose (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    path m Y hY L t = (psi m L).comp (U Y hY t) := by
  apply LinearMap.ext
  intro q
  rw [path_apply m Y hY L t ht]
  change _ = L (realize m (velocity (U Y hY t q)))
  rw [U_velocity,R_eq_S Y hY t ht _ (velocity_div q)]

/-- A bounded extension of the transposed action on solenoidal velocities. -/
def atTime (t : ℝ) : Sobolev (m:ℝ) →L[ℝ] ℝ :=
  adjoint m (t • Y) (solenoidalFields.smul_mem t hY) L 1

theorem atTime_apply (t : ℝ) (z : SmoothField) (hz : z ∈ solenoidalFields) :
    atTime m Y hY L t (realize m z) = L (realize m (R Y hY t z)) :=
  adjoint_apply m _ _ L 1 (right_mem_Icc.mpr zero_le_one) z hz

theorem transpose_signed (t : ℝ) :
    (psi m L).comp (U Y hY t) = psi m (atTime m Y hY L t) := by
  apply LinearMap.ext
  intro q
  change L (realize m (velocity (U Y hY t q))) = atTime m Y hY L t (realize m (velocity q))
  rw [U_velocity,atTime_apply _ _ _ _ _ _ (velocity_div q)]

theorem order_signed (t : ℝ) :
    OrderAtMost m ((psi m L).comp (U Y hY t)) := by
  rw [transpose_signed]
  exact finite_order m (t • Y) (solenoidalFields.smul_mem t hY) L 1

theorem signed_deriv (q : scalars) (t : ℝ) :
    HasDerivAt (fun s => psi m L (U Y hY s q))
      (psi m L (U Y hY t (curl (-mixed Y (velocity q))))) t := by
  let z := velocity q
  have hz : z ∈ solenoidalFields := velocity_div q
  let B := atTime m Y hY L t
  have he : (fun s => psi m L (U Y hY s q)) =
      fun s => B (realize m (R Y hY (s-t) z)) := by
    funext s
    change L (realize m (velocity (U Y hY s q))) = atTime m Y hY L t _
    rw [U_velocity,atTime_apply _ _ _ _ _ _ (R_solenoidal _ _ _ _),
      ←R_add _ _ _ _ _ hz,add_sub_cancel]
  have hk : velocity (curl (-mixed Y z)) = -mixed Y z := by
    rw [map_neg,map_neg]
    exact congrArg Neg.neg (SmoothVelocityHodge.biot_curl _ (mixed_divergence _ _)
      (mixed_mean_zero Y z hY hz))
  have hd := (R_hasDerivAt Y hY z hz m (t-t)).scomp (h := fun s => s-t) t ((hasDerivAt_id' t).sub_const t)
  rw [sub_self,R_zero Y hY _ hz,one_smul,←realize_mixed,←map_neg] at hd
  rw [he]
  change HasDerivAt _ (L (realize m (velocity (U Y hY t (curl (-mixed Y z)))))) _
  rw [U_velocity,hk,←atTime_apply _ _ _ _ _ _ (solenoidalFields.neg_mem (mixed_divergence _ _))]
  exact B.hasFDerivAt.comp_hasDerivAt t hd

end ControlFoundations.DistributionAction

