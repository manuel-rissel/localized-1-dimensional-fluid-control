module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Orbit
public import ScalarForcing.Insertion
public import ScalarForcing.CoastExistence

/-!
# Applying rapid insertion to the translated physical actuator

The ambient subspace contains the actuators in the original coordinates.
Pulling this subspace back by a translation lets us work in the geometric
chart without ever translating the prescribed background force.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalMean PhysicalTranslation ForcedGeometry
open Families ForcedSpace ForcedEvolution

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 750000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {a ν : ℝ} {m : ℕ} {D : SmoothFreeEvolution.Data ν} {Q : ℝ → ℝ}
    {e : Evolution C(K,phase m)}

theorem inserts_pull (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q)
    (z : ℝ × ℝ) (ha : 0 < a) (hs : a < 1/10) :
    Inserts (pull z (ambient e H.idle)) ha := by
  intro θ s hs₀ hs₁ hw Z hZ hinit _hmean
  rw [mem_pull] at hw ⊢
  have hY := translated_orbit ha hs z θ
  have hloop : translate z (rotW ha (θ+2*Real.pi)) = translate z (rotW ha (θ+0)) := by
    rw [rotW_periodic ha θ,add_zero]
  have hi : translate z (Z 0) = translate z (rotW ha (θ+0)) := by rw [hinit,add_zero]
  have hh : realize m (translate z (rotW ha (θ+0))) ∈ ambient e H.idle := by rwa [add_zero]
  exact insertion_mem hν hm H (τ := 2*Real.pi) (s := s)
    (Y := fun t => translate z (rotW ha (θ+t))) (Z := fun t => translate z (Z t))
    hs₀ hs₁.le hY hh (by rw [hloop]; exact hh) (translate_homogeneous z hZ)
    (by rw [hi]; exact hh)

theorem reversed_affine (D : SmoothFreeEvolution.Data ν) (hν : 0 ≤ ν)
    (z : ℝ × ℝ) (ha : 0 < a) (hs : a < 1/10) : ReversedAffine ν z ha :=
  fun θ => Coast.exists_affine D hν (by positivity : 0 < 2 * Real.pi)
    (translated_orbit ha hs z θ).reverse

/-- The actual model admits each intermediate insertion along the
moving Euler orbit. Both the reverse evolution and the forward
linearized solution are now accounted for. -/
theorem inserts_pull_full (hν : 0 < ν) (hm : 1 ≤ m) (H : Model e hν D Q)
    (z : ℝ × ℝ) (ha : 0 < a) (hs : a < 1/10) :
    Inserts (pull z (ambient e H.idle)) ha :=
  inserts_pull hν hm H z ha hs

end ControlFoundations.ScalarForcing
