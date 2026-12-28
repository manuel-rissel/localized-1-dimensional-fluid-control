module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AutonomousLinearizedEuler
public import FlowAnalysis.PhysicalPhaseSpace
public import FlowAnalysis.MixedLinearity

/-! # Positive-time realization of the homogeneous linearized equation -/

@[expose] public section
noncomputable section

namespace ControlFoundations.AdjointEvolution

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalMean AutonomousLinearizedEuler

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

def S (Y : SmoothField) (hY : Y ∈ solenoidalFields) (v : SmoothField) (t : ℝ) : SmoothField :=
  fromVelocity (-Y) v (solenoidalFields.neg_mem hY) (-t)

theorem S_initial (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (hv : v ∈ solenoidalFields) : S Y hY v 0 = v := by
  rw [S,neg_zero]
  exact fromVelocity_initial (-Y) v (solenoidalFields.neg_mem hY) hv

theorem S_solenoidal (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (t : ℝ) : S Y hY v t ∈ solenoidalFields :=
  fromVelocity_divergence _ _ _ _

theorem S_mean (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (t : ℝ) : physicalMean (S Y hY v t) = physicalMean v :=
  fromVelocity_mean _ _ _ _

theorem mixed_smul (n : ℕ) (Y v : SmoothField) (c : ℝ) :
    projectedMixed n (c • Y : SmoothField) v (smooth _) (smooth _) (periodic _) (periodic _) =
      c • projectedMixed n Y v (smooth _) (smooth _) (periodic _) (periodic _) :=
  MixedLinearity.projectedMixed_smul_left n Y v (smooth _) (smooth _) (periodic _) (periodic _) c

theorem S_hasDerivAt (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => realize m (S Y hY v s))
      (-projectedMixed m Y (S Y hY v t) (smooth _) (smooth _) (periodic _) (periodic _)) t := by
  have h : HasDerivAt (fun s => realize m (fromVelocity (-Y) v (solenoidalFields.neg_mem hY) s))
      (-projectedMixed m (-Y : SmoothField) (S Y hY v t)
        (smooth _) (smooth _) (periodic _) (periodic _)) (-t) :=
    fromVelocity_hasDerivAt (-Y) v (solenoidalFields.neg_mem hY) hv m (-t)
      ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩
  have he := mixed_smul m Y (S Y hY v t) (-1)
  rw [neg_one_smul] at he
  have he' : (-1 : ℝ) • Y = -Y := neg_one_smul ℝ Y
  rw [he'] at he
  rw [he,neg_neg] at h
  have hs := h.scomp t (hasDerivAt_id' t).neg
  rw [neg_one_smul] at hs
  exact hs

end ControlFoundations.AdjointEvolution
