module

public import Planar.InteriorProof.ScheduledPair

/-! # The launch scale, exponential factor and integrated force -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {ν a b r S c T δ : ℝ} {F : ℝ → H Ω}

def scale (T S b : ℝ) : ℝ := (T-b)/(2*S)

theorem scale_limit (T S : ℝ) : Tendsto (scale T S) (𝓝[<] T) (𝓝 0) := by
  have hc : Continuous (scale T S) := by unfold scale; fun_prop
  simpa only [scale,sub_self,zero_div] using
    (hc.continuousAt (x := T)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))

theorem scale_pos (hS : 0 < S) (hb : b < T) : 0 < scale T S b :=
  div_pos (sub_pos.mpr hb) (by positivity)

theorem scale_id (hS : 0 < S) (T b : ℝ) : T-b = 2*S*scale T S b :=
  (mul_div_cancel₀ (T-b) (by positivity : (2:ℝ)*S ≠ 0)).symm

theorem total_exponent (a : ℝ) (hS : 0 < S) (hb : b < T) (r : ℝ) :
    Real.exp (exponent a (scale T S b) b r + exponent a (scale T S b) r T) ≤
      (Real.exp (2*S*a))^2 := by
  have hh := scale_pos hS hb
  rw [exponent_add, sq, ← Real.exp_add, Real.exp_le_exp]
  unfold exponent
  rw [scale_id hS T b]
  field_simp
  exact le_of_eq (by ring)

/-- First decrease the linearized residual, then the time interval.
The body force remains the prescribed L² function on both passages. -/
theorem total_cost (ν : ℝ) (hS : 0 < S) (hT : 0 < T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℝ in 𝓝[<] T,
      cost ν (scale T S b) c F b T ≤ δ^2 := by
  have hlim : Tendsto (fun t : ℝ => 2*S*t^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => 2*S*t^2) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨c,hc,hc'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (hlim.eventually (gt_mem_nhds (by positivity : 0 < δ^2)))).exists
  refine ⟨c,hc,?_⟩
  have hd : Tendsto (fun b => T-b) (𝓝[<] T) (𝓝 0) := by
    have hc : Continuous (fun b => T-b) := continuous_const.sub continuous_id
    simpa only [sub_self] using (hc.continuousAt (x := T)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio T))
  have hw := (((Free.tailEnergy_small hT hf).comp hd).const_mul (1/ν)).const_add (2*S*c^2)
  have hl : 2*S*c^2 + (1/ν)*0 < δ^2 := by rw [mul_zero,add_zero]; exact hc'
  filter_upwards [hw.eventually (gt_mem_nhds hl),eventually_mem_nhdsWithin] with b h hb
  have hp : b < T := hb
  have hh := scale_pos hS hp
  have he : (T-b)*(c^2/scale T S b) = 2*S*c^2 := by
    rw [scale_id hS T b]
    field_simp
  change 2*S*c^2 + (1/ν)*Free.tailEnergy T F (T-b) < δ^2 at h
  rw [Free.tailEnergy, ite_eq_right (not_le.mpr (sub_pos.mpr hp)),sub_sub_cancel] at h
  rw [cost,he]
  exact h.le

end Planar.Interior.Passage
