module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.FullControl

/-! # The linearized Euler generator at an available direction

Only the first field needs available self-convection. This suffices when
a torque-free vorticity is coupled with an arbitrary four-moment test.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing
open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalQuadratic PhysicalTranslation PhysicalTranslatedControl
open ForcedSpace ForcedGeometry Families ForcedEvolution
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

def MixedClosure {m : ℕ} (A : Submodule ℝ (Sobolev (m:ℝ))) : Prop :=
  ∀ u v : SmoothField, u ∈ solenoidalFields → v ∈ solenoidalFields →
    selfConvection m u (smooth _) (periodic _) ∈ A →
    realize m u ∈ A → realize m v ∈ A →
    projectedMixed m u v (smooth _) (smooth _) (periodic _) (periodic _) ∈ A

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))}

theorem MixedClosure.pullback (h : MixedClosure A) (z : ℝ × ℝ) : MixedClosure (pull z A) := by
  intro u v hu hv hB hu' hv'
  change operator m z _ ∈ A
  rw [operator_mixed]
  exact h _ _ (translated_solenoidal z hu) (translated_solenoidal z hv)
    (by rw [← operator_selfConvection]; exact hB) ((mem_pull z u).mp hu') ((mem_pull z v).mp hv')

theorem mixedClosure {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {ν : ℝ} (e : Evolution C(K,phase m)) (hν : 0 < ν) (hm : 1 ≤ m)
    (D : SmoothFreeEvolution.Data ν) (Q : ℝ → ℝ) (H : Model e hν D Q) :
    MixedClosure (ambient e H.idle) := by
  intro u v hu hv hB hu' hv'
  have hd := AdjointEvolution.S_hasDerivAt u hu v hv m 0 (left_mem_Icc.mpr zero_le_one)
  rw [AdjointEvolution.S_initial u hu v hv] at hd
  have h := hd.tendsto_slope_zero_right
  rw [← neg_mem_iff]
  apply (isClosed_ambient _ H.idle).mem_of_tendsto h
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
  simp only [zero_add]
  exact (ambient e H.idle).smul_mem _ ((ambient e H.idle).sub_mem
    (AdjointEvolution.S_mem e hν hm D Q H u hu hB hu' v hv hv' s ⟨hs.1.le,hs.2⟩)
    (by rw [AdjointEvolution.S_initial u hu v hv]; exact hv'))

end ControlFoundations.ScalarForcing
