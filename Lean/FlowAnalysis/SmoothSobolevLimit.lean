module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevInterpolation
public import FlowAnalysis.RealSobolevDensity
public import FlowAnalysis.RealSobolevScale
public import FlowAnalysis.PhysicalSobolevLowering
public import FlowAnalysis.UniformCauchyInterpolation

@[expose] public section

/-! Uniform smooth limits obtained from L2 Cauchy estimates and high-order bounds. -/

noncomputable section

namespace FlowAnalysis.SmoothSobolevLimit

open Set Filter FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open SobolevInterpolation SobolevSmoothReconstruction
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance fastT2 : T2Space TorusL2 := fourier.isometry.isEmbedding.t2Space

theorem dist_ofSmooth_eq (m : ℕ) (u v : SmoothField) :
    dist (ofSmooth m u) (ofSmooth m v) = dist (realize m u) (realize m v) := by
  calc
    _ = ‖ofSmooth m (u - v)‖ := by rw [dist_eq_norm, map_sub]
    _ = ‖realize m (u - v)‖ := norm_ofSmooth m (u - v)
    _ = _ := by rw [map_sub, dist_eq_norm]

theorem ambient_apply (m : ℕ) (v : Space m) : ambient m v = v.val := rfl

theorem underlying_sub {s : ℝ} (u v : Sobolev s) : (u - v).val = u.val - v.val := rfl

theorem interpolation_pair (m : ℕ) (u v : SmoothField) :
    dist (ofSmooth m u) (ofSmooth m v) ^ 2 ≤
      dist (realize 0 u).val (realize 0 v).val *
        ‖realize (2 * m) u - realize (2 * m) v‖ := by
  rw [dist_ofSmooth_eq, dist_eq_norm, dist_eq_norm]
  have hi := norm_sq_le_L2_mul_high_of_order_eq (by norm_num :
    ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ))
    (realize m u - realize m v) (realize (2 * m) u - realize (2 * m) v)
    (by simp only [underlying_sub, PhysicalSobolevLowering.realize_underlying])
  simpa only [underlying_sub, PhysicalSobolevLowering.realize_underlying] using hi

/-- The all-order Cauchy upgrade requires only a uniform bound at twice the
desired order; no limit with high regularity is assumed. -/
theorem uniformCauchy_of_L2_and_high {α : Type*} {A : Set α}
    (u : ℕ → α → SmoothField) (m : ℕ)
    (hlow : UniformCauchySeqOn (fun n x => (realize 0 (u n x)).val) atTop A)
    {M : ℝ} (hM : 0 ≤ M)
    (hhigh : ∀ n x, x ∈ A → ‖realize (2 * m) (u n x)‖ ≤ M) :
    UniformCauchySeqOn (fun n x => ofSmooth m (u n x)) atTop A := by
  apply UniformCauchyInterpolation.of_sq_dist_le (C := 2 * M) (by positivity)
    (fun n x => ofSmooth m (u n x)) (fun n x => (realize 0 (u n x)).val) hlow
  intro n k x hx
  have hhi : ‖realize (2 * m) (u n x) - realize (2 * m) (u k x)‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans (by linarith [hhigh n x hx, hhigh k x hx])
  exact (interpolation_pair m (u n x) (u k x)).trans
    (mul_le_mul_of_nonneg_left hhi dist_nonneg)

/-- A coherent family in the completed real Sobolev spaces determines one
actual smooth periodic physical field. -/
def coherentField (w : ∀ m : ℕ, Space m)
    (hw : ∀ m, (w m).val.val = (w 0).val.val) : SmoothField :=
  ⟨physicalRepresentative (w 0).val.val
      (fun m => hw m ▸ (w m).val.property),
    physicalRepresentative_contDiff _ _, physicalRepresentative_periodic _ _⟩

theorem realize_coherentField (w : ∀ m : ℕ, Space m)
    (hw : ∀ m, (w m).val.val = (w 0).val.val) (m : ℕ) :
    realize m (coherentField w hw) = (w m).val := by
  apply Subtype.ext
  exact (physicalRepresentative_underlying _ _
    (RealSobolevReality.space_isReal 0 (w 0))).trans (hw m).symm

theorem exists_uniform_limit {α E : Type*} [UniformSpace E] [CompleteSpace E] [Nonempty E]
    {A : Set α} (u : ℕ → α → E) (hc : UniformCauchySeqOn u atTop A) :
    ∃ w : α → E, TendstoUniformlyOn u w atTop A := by
  refine ⟨fun x => limUnder atTop (fun n => u n x), ?_⟩
  exact hc.tendstoUniformlyOn_of_tendsto (fun x hx => (hc.cauchySeq hx).tendsto_limUnder)

set_option maxHeartbeats 300000 in
/-- Completeness constructs the limit; interpolation supplies every order;
coherence then gives one smooth physical representative for all of them. -/
theorem exists_smooth_limit {α : Type*} {A : Set α} (u : ℕ → α → SmoothField)
    (hlow : UniformCauchySeqOn (fun n x => (realize 0 (u n x)).val) atTop A)
    (hbound : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n x, x ∈ A → ‖realize m (u n x)‖ ≤ M) :
    ∃ v : α → SmoothField, ∀ m : ℕ,
      TendstoUniformlyOn (fun n x => realize m (u n x)) (fun x => realize m (v x)) atTop A := by
  classical
  have hc (m : ℕ) : UniformCauchySeqOn (fun n x => ofSmooth m (u n x)) atTop A := by
    obtain ⟨M, hM, hb⟩ := hbound (2 * m)
    exact uniformCauchy_of_L2_and_high u m hlow hM hb
  have hex (m : ℕ) := exists_uniform_limit (fun n x => ofSmooth m (u n x)) (hc m)
  choose w hwuni using hex
  have hwcoh (x : α) (hx : x ∈ A) (m : ℕ) : (w m x).val.val = (w 0 x).val.val := by
    have hm := (RealSobolevScale.toL2 m).continuous.tendsto (w m x) |>.comp
      ((hwuni m).tendsto_at hx)
    have h0 := (RealSobolevScale.toL2 0).continuous.tendsto (w 0 x) |>.comp
      ((hwuni 0).tendsto_at hx)
    simp only [Function.comp_def, RealSobolevScale.toL2_apply, ofSmooth_coe,
      PhysicalSobolevLowering.realize_underlying] at hm h0
    exact tendsto_nhds_unique hm h0
  let v (x : α) : SmoothField := if hx : x ∈ A then
    coherentField (fun m => w m x) (hwcoh x hx) else 0
  refine ⟨v, fun m => ?_⟩
  have hu := (ambient m).uniformContinuous.comp_tendstoUniformlyOn (hwuni m)
  simp only [Function.comp_def, ambient_apply, ofSmooth_coe] at hu
  apply hu.congr_right
  intro x hx
  dsimp only [v]
  rw [dite_eq_left hx, realize_coherentField]

end FlowAnalysis.SmoothSobolevLimit
