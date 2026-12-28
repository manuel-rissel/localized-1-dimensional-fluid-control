module

public import Planar.InteriorProof.ForcedSchedule

/-! # The Euler clock and cancellation in the scaled vorticity residual -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {K : Type} [MetricSpace K] {ν h s b t : ℝ} {dom : Domain Ω Γ}

/-- An Euler-time reference field with a strong curl derivative. -/
structure Motion (Ω : Set Plane) where
  q : ℝ → Data Ω
  r : ℝ → Scalar Ω
  cont : Continuous q
  slope : Continuous r
  deriv : ∀ t, HasDerivAt (fun u => (q u).1) (r t) t

def Euler (dom : Domain Ω Γ) (Y : Motion Ω) (D : Data Ω) (s t : ℝ) : Prop :=
  ∀ u ∈ Icc s t, Y.q u ∈ valid dom ∧ Y.r u = D.1 - (Y.q u).2.2.1 (Y.q u).1

def defect (ν : ℝ) (Y Z : Data Ω) (r : Scalar Ω) : Scalar Ω :=
  ν • Y.2.2.2 - linearized Y Z - r

def Accuracy (dom : Domain Ω Γ) (ν : ℝ) (Y : Motion Ω) (Z : Curve Ω K)
    (s t c : ℝ) : Prop :=
  ∀ u ∈ Icc s t, ∀ k, Z.q (u,k) ∈ valid dom ∧
    ‖defect ν (Y.q u) (Z.q (u,k)) (Z.r (u,k))‖ < c

def clock (h b s u : ℝ) := s + (u-b)/h

theorem clock_deriv (h b s u : ℝ) : HasDerivAt (clock h b s) h⁻¹ u := by
  unfold clock
  simpa only [one_div] using (((hasDerivAt_id' u).sub_const b).div_const h).const_add s

/-- The physical vorticity is h⁻¹ ξ + z. -/
def run (Y : Motion Ω) (Z : Curve Ω K) (h b s : ℝ) : Curve Ω K where
  q x := h⁻¹ • Y.q (clock h b s x.1) + Z.q (clock h b s x.1,x.2)
  r x := h⁻¹ • (h⁻¹ • Y.r (clock h b s x.1) + Z.r (clock h b s x.1,x.2))
  cont := by
    have hu : Continuous (clock h b s) := continuous_iff_continuousAt.mpr fun u => (clock_deriv h b s u).continuousAt
    exact ((continuous_const (y := h⁻¹)).smul (Y.cont.comp (hu.comp continuous_fst))).add
      (Z.cont.comp ((hu.comp continuous_fst).prodMk continuous_snd))
  slope := by
    have hu : Continuous (clock h b s) := continuous_iff_continuousAt.mpr fun u => (clock_deriv h b s u).continuousAt
    exact (continuous_const (y := h⁻¹)).smul
      (((continuous_const (y := h⁻¹)).smul (Y.slope.comp (hu.comp continuous_fst))).add
        (Z.slope.comp ((hu.comp continuous_fst).prodMk continuous_snd)))
  deriv u k := by
    have he := ((Y.deriv (clock h b s u)).const_smul h⁻¹).add (Z.deriv (clock h b s u) k)
    exact he.scomp u (clock_deriv h b s u)

theorem run_residual (ν : ℝ) (hh : 0 < h) (Y Z D : Data Ω) (r : Scalar Ω) :
    h • (drift ν (h⁻¹ • Y + Z) -
      (h⁻¹ • (h⁻¹ • (D.1 - Y.2.2.1 Y.1) + r) - (h⁻¹ * h⁻¹) • D.1)) =
    defect ν Y Z r + h • drift ν Z := by
  change h • (ν • (h⁻¹ • Y.2.2.2 + Z.2.2.2) -
    (h⁻¹ • Y.2.2.1 + Z.2.2.1) (h⁻¹ • Y.1 + Z.1) - _) = _
  simp only [defect, drift, linearized, add_apply,
    smul_apply, map_add, map_smul, smul_sub, smul_add]
  simp only [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, ← mul_assoc]
  rw [show h * ν * h⁻¹ = ν by field_simp]
  module

theorem run_operator (hh : 0 < h) (Y Z : Data Ω) :
    h • (h⁻¹ • Y + Z).2.2.1 = Y.2.2.1 + h • Z.2.2.1 := by
  change h • (h⁻¹ • Y.2.2.1 + Z.2.2.1) = _
  rw [smul_add, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]

end Planar.Interior.Passage
