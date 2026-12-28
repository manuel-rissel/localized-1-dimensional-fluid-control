module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Compact
public import FlowAnalysis.MathlibImports

/-! # A strongly continuous two-time kernel, Section A.1.3

The first coordinate of a path on the square is the initial time.
Every integration variable in the interval is left unchanged by clip.
No norm continuity of the transport operator is assumed.
-/
@[expose] public noncomputable section
namespace Planar.Linearised
open Set Filter MeasureTheory
open scoped Interval Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {S : ℝ}
abbrev Time (S : ℝ) := ↥(Icc (0:ℝ) S)
set_option maxHeartbeats 1000000

structure Kernel (S : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  time : 0 ≤ S
  op : Time S → Time S → E →L[ℝ] E
  strong : Continuous (fun p : (Time S × Time S) × E => op p.1.1 p.1.2 p.2)
  bound : ℝ
  nonneg : 0 ≤ bound
  estimate : ∀ t r, ‖op t r‖ ≤ bound

namespace Kernel
local notation "I" => Time S
variable (K : Kernel S E)

def clip := projIcc (0:ℝ) S K.time

omit [CompleteSpace E] in
theorem clip_continuous : Continuous K.clip := continuous_projIcc

omit [CompleteSpace E] in
@[simp] theorem clip_eq (t : I) : K.clip t = t := projIcc_of_mem K.time t.property

omit [CompleteSpace E] in
theorem between (s t : I) {r : ℝ} (hr : r ∈ uIcc (s:ℝ) t) : (K.clip r : ℝ) = r :=
  congrArg Subtype.val (projIcc_of_mem K.time (uIcc_subset_Icc s.property t.property hr))

/-- Joint evaluation of the kernel on a path. -/
def action (u : C(I × I,E)) (p : I × I) (r : ℝ) :=
  K.op p.2 (K.clip r) (u (p.1,K.clip r))

omit [CompleteSpace E] in
theorem action_continuous (u : C(I × I,E)) : Continuous (Function.uncurry (K.action u)) :=
  K.strong.comp ((continuous_fst.snd.prodMk (K.clip_continuous.comp continuous_snd)).prodMk
    (u.continuous.comp (continuous_fst.fst.prodMk (K.clip_continuous.comp continuous_snd))))

omit [CompleteSpace E] in
theorem slice (u : C(I × I,E)) (p : I × I) : Continuous (K.action u p) :=
  (K.action_continuous u).comp (continuous_const.prodMk continuous_id)

def integral (u : C(I × I,E)) : C(I × I,E) where
  toFun p := ∫ r in (p.1 : ℝ)..(p.2 : ℝ), K.action u p r
  continuous_toFun := by
    have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) (K.action_continuous u) (continuous_subtype_val.comp continuous_snd)
    have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) (K.action_continuous u) (continuous_subtype_val.comp continuous_fst)
    refine (h₁.sub h₂).congr ?_
    intro p
    exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
      ((K.slice u p).intervalIntegrable 0 p.1) ((K.slice u p).intervalIntegrable p.1 p.2)).symm

omit [CompleteSpace E] in
theorem action_le (u : C(I × I,E)) (p : I × I) (r : ℝ) :
    ‖K.action u p r‖ ≤ K.bound * ‖u (p.1,K.clip r)‖ :=
  ((K.op _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (K.estimate _ _) (norm_nonneg _))

omit [CompleteSpace E] in
theorem length_le (s t : I) : |(t:ℝ) - s| ≤ S := by
  obtain ⟨hs,hs'⟩ := s.property
  obtain ⟨ht,ht'⟩ := t.property
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [CompleteSpace E] in
theorem integral_le (u : C(I × I,E)) : ‖K.integral u‖ ≤ (K.bound*S) * ‖u‖ := by
  have hS := K.time
  have hk := K.nonneg
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  change ‖∫ r in (p.1:ℝ)..(p.2:ℝ), K.action u p r‖ ≤ _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (p.1:ℝ)) (b := (p.2:ℝ))
    (fun r _ => (K.action_le u p r).trans (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) hk))
  have aux := mul_le_mul_of_nonneg_left (length_le p.1 p.2) (show 0 ≤ K.bound * ‖u‖ by positivity)
  exact h.trans (by linarith only [aux])

def step : C(I × I,E) →L[ℝ] C(I × I,E) :=
  LinearMap.mkContinuous
    { toFun := K.integral
      map_add' := by
        intro u v
        ext p
        change (∫ r in (p.1:ℝ)..(p.2:ℝ), K.action (u+v) p r) =
          (∫ r in (p.1:ℝ)..(p.2:ℝ), K.action u p r) +
           ∫ r in (p.1:ℝ)..(p.2:ℝ), K.action v p r
        rw [← intervalIntegral.integral_add ((K.slice u p).intervalIntegrable _ _)
          ((K.slice v p).intervalIntegrable _ _)]
        simp [action]
      map_smul' := by
        intro c u
        ext p
        change (∫ r in (p.1:ℝ)..(p.2:ℝ), K.action (c • u) p r) =
          c • ∫ r in (p.1:ℝ)..(p.2:ℝ), K.action u p r
        simp [action,intervalIntegral.integral_smul] }
    (K.bound*S) K.integral_le

end Kernel
end Planar.Linearised
