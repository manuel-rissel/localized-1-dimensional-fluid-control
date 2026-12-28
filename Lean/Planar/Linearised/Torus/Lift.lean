module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Scale

/-! # Intrinsic Sobolev data for the periodic scalar equation

Admissibility is expressed solely by the physical Fourier condition
and convergence of the physical norms of differences.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Filter MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space)
open scoped Topology
set_option maxHeartbeats 850000

private theorem sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (x y : E) :
    T x - T y = T (x-y) := (map_sub T x y).symm

def Regular (m : ℕ) (w : Scalar) : Prop := MemHs m (encode w)

def ContinuousHs {X : Type*} [TopologicalSpace X] (m : ℕ) (f : X → Scalar) : Prop :=
  (∀ x, Regular m (f x)) ∧ ∀ x, Tendsto (fun y => hsNorm m (encode (f y - f x))) (𝓝 x) (𝓝 0)

variable {m : ℕ} {w : Scalar} {X : Type*} [TopologicalSpace X] {f : X → Scalar}

def Regular.up (h : Regular m w) : Space m :=
  ((physical_range_iff m (encode w)).mpr ⟨encode_real w,h⟩).choose

theorem Regular.physical_up (h : Regular m w) : physical m h.up = encode w :=
  ((physical_range_iff m (encode w)).mpr ⟨encode_real w,h⟩).choose_spec

theorem Regular.scalar_up (h : Regular m w) : scalar m h.up = w :=
  scalar_encode m h.physical_up

theorem Regular.norm_up (h : Regular m w) : period * ‖h.up‖ = hsNorm m (encode w) :=
  (physical_norm m h.up).symm.trans (congrArg (hsNorm m) h.physical_up)

theorem ContinuousHs.continuous_up (h : ContinuousHs m f) :
    Continuous (fun x => (h.1 x).up) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd := (h.2 x).div_const period
  rw [zero_div] at hd
  refine hd.congr (fun y => ?_)
  dsimp only
  rw [map_sub encode,← (h.1 y).physical_up,← (h.1 x).physical_up,sub_apply (physical m),physical_norm,
    mul_div_cancel_left₀ _ period_pos.ne']

def ContinuousHs.up (h : ContinuousHs m f) : C(X, Space m) := ⟨_,h.continuous_up⟩

theorem continuousHs_of_lift (v : C(X,Space m)) (hv : ∀ x, scalar m (v x) = f x) :
    ContinuousHs m f := by
  refine ⟨fun x => (hv x) ▸ (show Regular m (scalar m (v x)) from scalar_mem m (v x)),?_⟩
  intro x
  have he : Tendsto (fun y => period * ‖v y - v x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y => period * ‖v y - v x‖) :=
      continuous_const.mul (v.continuous.sub continuous_const).norm
    simpa only [sub_self,norm_zero,mul_zero] using hc.tendsto x
  refine squeeze_zero (fun y => ?_) (fun y => ?_) he
  · unfold hsNorm
    exact mul_nonneg period_pos.le (Real.sqrt_nonneg _)
  · rw [← hv,← hv,sub_apply (scalar m)]
    exact scalar_norm_le _ _

theorem continuousHs_iff (m : ℕ) (f : X → Scalar) :
    ContinuousHs m f ↔ ∃ v : C(X,Space m), ∀ x, scalar m (v x) = f x :=
  ⟨fun h => ⟨h.up,fun x => (h.1 x).scalar_up⟩,fun ⟨v,hv⟩ => continuousHs_of_lift v hv⟩

end Planar.Linearised.Periodic
