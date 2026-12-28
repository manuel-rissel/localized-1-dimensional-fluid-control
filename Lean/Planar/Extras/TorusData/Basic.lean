module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Strong
public import Planar.Periodic.LowOrder

/-! # Strong regularity and data dependence in physical coordinates -/

@[expose] public noncomputable section
namespace Planar.Extras.TorusData

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev PhysicalForcedReference PhysicalObservations EnergyApproximation
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

def Data (m : ℕ) (T : ℝ) (x : L2) (f : ℝ → L2) : Prop :=
  Velocity x ∧ MemL2Hs (m-1) T f ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t)

def StrongOn (j : ℕ) (b T : ℝ) (u : ℝ → L2) : Prop :=
  (∃ w : ℝ → PeriodRealSobolev.Space period_pos (j:ℝ),
    ContinuousOn w (Icc b T) ∧ ∀ t ∈ Icc b T, (w t).val = u t) ∧
  (∀ᵐ t ∂volume.restrict (Icc b T), MemHs (j+1) (u t)) ∧
  IntegrableOn (fun t => hsNorm (j+1) (u t) ^ 2) (Icc b T)

def Stable (j : ℕ) (b T : ℝ) (v : ℕ → ℝ → L2) (u : ℝ → L2) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc b T, hsNorm j (v n t - u t) < ε) ∧
  Tendsto (fun n => ∫ t in Icc b T, hsNorm (j+1) (v n t - u t) ^ 2) atTop (𝓝 0)

variable {j : ℕ} {b T : ℝ} {u : ℝ → L2}

/-- The order used in the time supremum is available at every point. -/
theorem StrongOn.mem (hu : StrongOn j b T u) {t : ℝ} (ht : t ∈ Icc b T) :
    MemHs j (u t) := by
  obtain ⟨w, _, he⟩ := hu.1
  rw [← he t ht]
  exact SobolevNorm.memHs j _

theorem StrongOn.continuous (hu : StrongOn j b T u) :
    ContinuousOn u (Icc b T) := by
  obtain ⟨w, hw, he⟩ := hu.1
  exact ((PeriodRealSobolev.inclusion period_pos (j:ℝ) (Nat.cast_nonneg j)).continuous.comp_continuousOn
    hw).congr fun t ht => (he t ht).symm

theorem mem_physical (j : ℕ) (w : SmoothField) : MemHs j (physical w) := by
  rw [← realization_realize j]
  exact SobolevNorm.memHs j (PeriodRealSobolev.rescale period_pos (j:ℝ) (realize j w))

/-- Physical order-zero forcing requires only space-time square integrability. -/
theorem force_zero {r : ℕ} {f : ℝ → L2} (hf : MemL2Hs r T f) :
    MemL2Hs 0 T f := by
  have h := memLp_data hf
  refine ⟨hf.1, Eventually.of_forall fun _ => SobolevNorm.memHs_zero _, ?_⟩
  simp only [SobolevNorm.hsNorm_zero, ordinaryL2Norm, mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).const_mul _

end Planar.Extras.TorusData
