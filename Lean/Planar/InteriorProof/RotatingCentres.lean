module

public import Planar.InteriorProof.CircularProfiles

/-! # Complex centres and separation for shifts near a half-turn -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set hiding center
open Filter MeasureTheory LocalizedBoundary
open LocalizedBoundary.Spatial hiding turn
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
open Rotations (turn)
open scoped Real

theorem phase_smooth : ContDiff ℝ ∞ phase :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem phase_deriv (t : ℝ) : HasDerivAt phase (Complex.I * phase t) t := by
  have h := ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp
  rw [Complex.ofReal_one,one_mul,mul_comm] at h
  exact h

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem phase_sub (t s : ℝ) : phase (t-s) = phase t * phase (-s) := by
  rw [sub_eq_add_neg]
  simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_half : phase (-π) = -1 := by
  rw [phase,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one]

theorem turn_smooth (d p : ℂ) : ContDiff ℝ ∞ (fun t => turn d (phase t) p) :=
  contDiff_const.add (phase_smooth.mul contDiff_const)

theorem travel_center (z : Plane) (d p : ℂ) (t : ℝ) :
    HasDerivAt (fun r => center z (turn d (phase r) p))
      (J (center z (turn d (phase t) p) - center z d)) t := by
  have hd := ((phase_deriv t).mul_const (p-d)).const_add d
  have he := (Complex.equivRealProdCLM.hasFDerivAt.comp_hasDerivAt t hd).const_add z
  rw [mul_assoc] at he
  have hj : J (center z (turn d (phase t) p) - center z d) =
      Complex.equivRealProdCLM (Complex.I * (phase t * (p-d))) := by
    simp [J,center,turn]
  rw [hj]
  exact he

theorem circular_turn {f : Plane → ℝ} (hf : Circular f) (z : Plane) (d p : ℂ) :
    Rotating (center z d) (fun t => move f (center z (turn d (phase t) p))) :=
  hf.rotate (contDiff_const.add (Complex.equivRealProdCLM.contDiff.comp (turn_smooth d p)))
    (travel_center z d p)

theorem circular_turn_zero {f : Plane → ℝ} (hf : Circular f) (z : Plane) (p : ℂ) :
    Rotating z (fun t => move f (center z (phase t * p))) := by
  simpa only [turn,sub_zero,zero_add,show center z 0 = z by simp [center]]
    using circular_turn hf z 0 p

theorem turn_separation (d p q : ℂ) (t s : ℝ) :
    ‖turn d (phase (t-s)) p - turn d (phase t) q‖ =
      ‖turn d (phase (-s)) p - q‖ := by
  have he : turn d (phase (t-s)) p - turn d (phase t) q =
      phase t * (turn d (phase (-s)) p - q) := by
    rw [phase_sub]
    unfold turn
    ring
  rw [he,norm_mul,phase_norm,one_mul]

theorem half_separation {d p q : ℂ} {r : ℝ} (hr : r < ‖turn d (-1) p - q‖) :
    ∀ᶠ s : ℝ in 𝓝 π, ∀ t : ℝ,
      r < ‖turn d (phase (t-s)) p - turn d (phase t) q‖ := by
  have hc : Continuous (fun s : ℝ => ‖turn d (phase (-s)) p - q‖) :=
    (((turn_smooth d p).continuous.comp continuous_neg).sub continuous_const).norm
  have hh : r < ‖turn d (phase (-π)) p - q‖ := by rwa [phase_half]
  filter_upwards [(hc.continuousAt (x := π)).eventually (lt_mem_nhds hh)] with s hs t
  rw [turn_separation]
  exact hs

theorem half_interval {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 π, P s) :
    ∃ δ : ℝ, 0 < δ ∧ δ < π ∧ ∀ s : ℝ, |s-π| < δ → P s := by
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨min d (π/2), by positivity, (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos),
    fun s hs => he (by rw [Real.dist_eq]; exact (lt_min_iff.mp hs).1)⟩

end Planar.Interior.Passage
