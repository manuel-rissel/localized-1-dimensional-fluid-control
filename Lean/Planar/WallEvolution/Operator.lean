module

public import Planar.WallEvolution.Graph

/-! # The solution operator on the whole space of velocity jets -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage

variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s S t a ε δ : ℝ} {v z : X Ω}

/-- The operator is determined by the residual formulation of the
linearized equation. No solvability hypothesis appears in its definition. -/
theorem operator_exists (h : Rich dom Y S) (hs : s ∈ Icc (0:ℝ) S) :
    ∃ U : X Ω →L[ℝ] X Ω, ∀ v z, Response dom Y s S v z ↔ U v = z := by
  choose f hf using exists_response h hs
  have hsmul (c : ℝ) (x : X Ω) : f (c • x) = c • f x :=
    unique hs (hf _) (multiply (hf x) c)
  have hneg (x : X Ω) : f (-x) = -f x := by simpa using hsmul (-1) x
  have hadd (x y : X Ω) : f (x+y) = f x + f y := by
    have h' := unique hs (hf _) (subtract (hf x) (hf (-y)))
    simpa [hneg] using h'
  let A : X Ω →ₗ[ℝ] X Ω := { toFun := f, map_add' := hadd, map_smul' := hsmul }
  obtain ⟨a,_,ha⟩ := exists_bound Y 0 S
  let R := (reconstruction dom.curl_bijective).toContinuousLinearMap
  let M := Real.sqrt (Real.exp (a*(S-s)))
  have hb (v : X Ω) : ‖A v‖ ≤ ‖R‖ * (M * ‖curl Ω‖) * ‖v‖ := by
    have hi : ‖curl Ω (A v)‖^2 ≤ Real.exp (a*(S-s)) * ‖curl Ω v‖^2 := by
      have h' := stability (hf v) (hf 0) ha hs
      have h0 : f 0 = 0 := A.map_zero
      rw [h0,map_zero,dist_zero_right,dist_zero_right] at h'
      exact h'
    have hw := Real.le_sqrt_of_sq_le hi
    rw [Real.sqrt_mul (Real.exp_pos _).le,Real.sqrt_sq (norm_nonneg _)] at hw
    have he : R (curl Ω (A v)) = A v := reconstruction_curl dom.curl_bijective _
    calc
      _ = ‖R (curl Ω (A v))‖ := congrArg norm he.symm
      _ ≤ ‖R‖ * ‖curl Ω (A v)‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (M * (‖curl Ω‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left ((curl Ω).le_opNorm _)
          (Real.sqrt_nonneg _))) (norm_nonneg R)
      _ = _ := by ring
  refine ⟨A.mkContinuous _ hb,fun v z => ⟨fun hr => unique hs (hf _) hr,?_⟩⟩
  rintro rfl
  exact hf _

def evolution (h : Rich dom Y S) (hs : s ∈ Icc (0:ℝ) S) : X Ω →L[ℝ] X Ω :=
  (operator_exists h hs).choose

theorem graph (h : Rich dom Y S) (hs : s ∈ Icc (0:ℝ) S) :
    Response dom Y s S v z ↔ evolution h hs v = z :=
  (operator_exists h hs).choose_spec v z

theorem response (h : Rich dom Y S) (hs : s ∈ Icc (0:ℝ) S) (v : X Ω) :
    Response dom Y s S v (evolution h hs v) :=
  (graph h hs).mpr rfl

theorem terminal (h : Rich dom Y S) (hS : 0 ≤ S) (v : X Ω) :
    evolution h (right_mem_Icc.mpr hS) v = v := by
  obtain ⟨P,_,h₁,h₂⟩ := seq_response (response h (right_mem_Icc.mpr hS) v)
  exact dom.curl_bijective.1 (tendsto_nhds_unique h₂ h₁)

end Planar.Interior.WallEvolution
