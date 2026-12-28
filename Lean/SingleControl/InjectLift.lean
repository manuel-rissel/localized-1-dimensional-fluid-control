module
public import SingleControl.InjectCompact
public import Boundary.WallBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Construction of the wall heat path from a flux lift -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

open scoped ContDiff
variable {a b : ℝ → ℝ} {u : Plane → ℝ}

/-- A smooth extension of one wall profile, including a vector field whose
divergence is the extension. No condition on its normal component is imposed. -/
structure Lift (Ω : Set Plane) (u : Plane → ℝ) where
  q : Scalar Ω
  D : H Ω
  V : H Ω
  trace : LiftGraph q D u
  divergence : ∀ p : TestSpace Ω, ⟪testGrad Ω p,V⟫_ℝ = -⟪p.val,q⟫_ℝ

def Lift.force (L : Lift Ω u) (a b : ℝ → ℝ) (t : ℝ) :=
  b t • L.V - a t • L.D

structure Amplitude (S : ℝ) (a b : ℝ → ℝ) : Prop where
  start : a 0 = 0
  smooth : ∀ t ∈ Icc 0 S, HasDerivAt a (b t) t
  slope : ContinuousOn b (Icc 0 S)

theorem Amplitude.continuous (h : Amplitude S a b) : ContinuousOn a (Icc 0 S) :=
  fun t ht => (h.smooth t ht).continuousAt.continuousWithinAt

theorem compact_mem {Y : Type*} [NormedAddCommGroup Y] {u : ℝ → Y}
    (h : ContinuousOn u (Icc 0 S)) : MemLp u 2 τ :=
  (memLp_two_iff_integrable_sq_norm (h.aestronglyMeasurable measurableSet_Icc)).mpr
    ((h.norm.pow 2).integrableOn_compact isCompact_Icc)

theorem Lift.mem (L : Lift Ω u) (h : Amplitude S a b) : MemLp (L.force a b) 2 τ :=
  compact_mem (((h.slope.smul (continuousOn_const (c := L.V))).sub
    (h.continuous.smul (continuousOn_const (c := L.D)))))

theorem Lift.flux (L : Lift Ω u) (h : Amplitude S a b) :
    WeakFlux S (fun t => a t • L.q) (fun t => -(b t • L.V)) := by
  intro p t ht
  have hb : IntervalIntegrable b volume 0 t :=
    (h.slope.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have he : (∫ s in (0:ℝ)..t, b s) = a t-a 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => h.smooth s (Icc_subset_Icc_right ht.2 ((uIcc_of_le ht.1) ▸ hs))) hb
  rw [← sub_smul,intervalIntegral.integral_neg,intervalIntegral.integral_smul_const,
    he,inner_neg_right,real_inner_smul_right,real_inner_smul_right,L.divergence,mul_neg,neg_neg]

theorem drift_zero (Ω : Set Plane) : DriftMultiplier (0 : Scalar Ω →L[ℝ] H Ω) := by
  refine ⟨0,fun v => ?_,fun _ _ _ _ => inner_zero_right _⟩
  filter_upwards [Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx
  simp only [zero_apply,hx,Pi.zero_apply,smul_zero]

end SingleControl.Injection
