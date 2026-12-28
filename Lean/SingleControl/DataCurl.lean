module
public import Boundary.ControlledEvolution
import Mathlib.Tactic.Ring

/-! # Causal curl comparison for two initial states

The estimates of Boundary.StrongDependence apply to different incoming
vorticities once the initial norm is retained in the inequality. -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {ν K T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {x y : X Ω} {F G : ℝ → H Ω}
    {a : EnergyVelocity Ω ν T (val Ω x) F} {b : EnergyVelocity Ω ν T (val Ω y) G}

/-- The difference estimate on an arbitrary initial interval. -/
theorem from_start (p : CurlPath a) (q : CurlPath b)
    (h : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) (s : ℝ) (hs : s ∈ Icc 0 T) :
    ‖p.z s - q.z s‖^2 ≤ ‖curl Ω x - curl Ω y‖^2 + curlConstant Ω K ν *
      ((∫ r in Ioc 0 s, ‖F r - G r‖^2) +
        ∫ r in Ioc 0 s, Free.mixed (a.w-b.w) (fun t => (scalarFour (q.z t))^2) r) := by
  obtain ⟨a',_,hw,p',hz,_⟩ := p.restrict_time hs.2
  obtain ⟨b',_,hw',q',hz',_⟩ := q.restrict_time hs.2
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc (0:ℝ) s ⊆ Icc 0 T from Icc_subset_Icc_right hs.2)
  have h₀ : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,hs.1⟩
  have hd := p'.difference q' h l hν (hf.mono_measure hμ) (hg.mono_measure hμ) 0 h₀
  rw [← p'.value 0 h₀ x a'.initial.symm,← q'.value 0 h₀ y b'.initial.symm,hz,hz',hw,hw',
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo] at hd
  exact hd

/-- The inverse curl controls the entire velocity difference, including
the kinetic factor appearing in the interpolation inequality. -/
theorem mixed_curl_control (p : CurlPath a) (q : CurlPath b)
    (h : Domain Ω Γ) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᵐ r ∂τ, C * Free.mixed (a.w-b.w) (fun t => (scalarFour (q.z t))^2) r ≤
      C * ‖(reconstruction h.curl_bijective).toContinuousLinearMap‖^2 *
        (scalarFour (q.z r))^2 * ‖p.z r - q.z r‖^2 := by
  let D := (reconstruction h.curl_bijective).toContinuousLinearMap
  filter_upwards [p.agrees,q.agrees] with r hp hq
  let u := a.w r - b.w r
  have hu : D (p.z r - q.z r) = u := by
    rw [hp,hq,← map_sub]
    exact reconstruction_curl h.curl_bijective _
  have hu' : ‖u‖ ≤ ‖D‖ * ‖p.z r - q.z r‖ :=
    (congrArg norm hu).symm.le.trans (D.le_opNorm _)
  refine le_trans (b := C * ((‖D‖ * ‖p.z r - q.z r‖)^2 * (scalarFour (q.z r))^2)) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (norm_val_le Ω u) (norm_nonneg u)).trans
        (by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hu' 2)) (sq_nonneg _)) hc
  · unfold D
    exact le_of_eq (by ring)


end SingleControl.Reversal
