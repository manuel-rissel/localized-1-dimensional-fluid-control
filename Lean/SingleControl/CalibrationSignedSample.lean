module
public import SingleControl.CalibrationShiftLimit
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Signed prefix integrals -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}
variable {a b t μ : ℝ} {w : Cone.Rough.V (interior A) T} {M N : Scalar (interior A) →L[ℝ] H (interior A)}

def integrated (a b t : ℝ) (w : Cone.Rough.V (interior A) T) (d : Scalar (interior A)) :=
  ∫ r in Ioc a b ∩ Iic t, ⟪curl (interior A) (w r),d⟫_ℝ

def signedSamples (p : ι → Slot) (σ : ι → ℝ → ℝ) (Z : ℝ → Scalar (interior A))
    (t : ℝ) (d : Scalar (interior A)) :=
  ∑ i, ∫ r in Ioc (0:ℝ) t ∩ times (p i).stop (p i).r, σ i r * ⟪Z r,d⟫_ℝ

theorem Cut.test_drift (q : Cut dom T Δ γ h β C p l G B)
    (hM : ∀ u : Scalar (interior A), ⇑(M u) =ᵐ[volume.restrict (interior A)] fun x => u x • q.V x)
    (t : ℝ) (z : X (interior A)) :
    q.driftPrefix t z = signedSamples p q.σ q.Z t (derivative dom M (curl (interior A) z)) := by
  unfold Cut.driftPrefix testedPrefix signedSamples
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  exact Eventually.of_forall fun r => drift_test dom M hM q.nn q.bounded _ z _

theorem integral_window (ha : 0 ≤ a) (ht : t ∈ Icc 0 T) (y : ℝ → ℝ) (F : Load (interior A) T)
    (z : X (interior A)) (he : ∀ᵐ r ∂time T, F r z = (Ioc a b).indicator y r) :
    (∫ r in (0:ℝ)..t, F r z) = ∫ r in Ioc a b ∩ Iic t, y r := by
  have hm : volume.restrict (Ioc (0:ℝ) t) ≤ time T :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hi : Ioc (0:ℝ) t ∩ Ioc a b = Ioc a b ∩ Iic t := by
    ext r
    simp only [mem_inter_iff,mem_Ioc,mem_Iic]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.trans_lt h.1.1,h.2⟩,h.1⟩⟩
  rw [intervalIntegral.integral_of_le ht.1,integral_congr_ae (he.filter_mono (ae_mono hm)),
    setIntegral_indicator measurableSet_Ioc,hi]

def window (a b μ : ℝ) (M N : Scalar (interior A) →L[ℝ] H (interior A)) :=
  (Ioc a b).indicator (fun _ => M + μ • N)

theorem window_rate (dom : Domain (interior A) Γ) (he : Transported B (window a b μ M N))
    (w : Cone.Rough.V (interior A) T) (z : X (interior A)) :
    ∀ᵐ r ∂time T, B w r z =
      (Ioc a b).indicator (fun r => -⟪curl (interior A) (w r),derivative dom M (curl (interior A) z)⟫_ℝ -
        μ * ⟪curl (interior A) (w r),derivative dom N (curl (interior A) z)⟫_ℝ) r := by
  filter_upwards [he w] with r hr
  rw [hr,← gradient_pair,window]
  by_cases h : r ∈ Ioc a b
  · rw [indicator_of_mem h,indicator_of_mem h,derivative_curl,derivative_curl,
      ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
      add_apply,smul_apply,inner_add_left,real_inner_smul_left,neg_add,sub_eq_add_neg]
  rw [indicator_of_notMem h,indicator_of_notMem h]
  simp

theorem window_limit (dom : Domain (interior A) Γ) (ha : 0 ≤ a) (hb : b ≤ T) (ht : t ∈ Icc 0 T)
    (he : Transported B (window a b μ M N)) (w : Cone.Rough.V (interior A) T) (z : X (interior A)) :
    (∫ r in (0:ℝ)..t, B w r z) =
      -integrated a b t w (derivative dom M (curl (interior A) z)) -
      μ * integrated a b t w (derivative dom N (curl (interior A) z)) := by
  have hi (d : Scalar (interior A)) : IntegrableOn (fun r => ⟪curl (interior A) (w r),d⟫_ℝ) (Ioc a b ∩ Iic t) := by
    exact IntegrableOn.mono_set
      ((((curl (interior A)).comp_memLp' (Lp.memLp w)).integrable (by norm_num)).inner_const d)
      (inter_subset_left.trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)))
  have h₁ : IntegrableOn (fun r => -⟪curl (interior A) (w r),derivative dom M (curl (interior A) z)⟫_ℝ)
      (Ioc a b ∩ Iic t) := (hi _).neg
  have h₂ := (hi (derivative dom N (curl (interior A) z))).const_mul μ
  rw [integral_window ha ht _ _ _ (window_rate dom he w z),
    integral_sub h₁ h₂,integral_neg,integral_const_mul]
  rfl

end SingleControl.Calibration
