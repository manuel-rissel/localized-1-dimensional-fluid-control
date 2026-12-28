module

public import Planar.DiskControl.Quotient

/-! # A short circular reference motion -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
open WallEvolution (state)
variable {U V : Data Ω} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {L : Solenoidal Ω →L[ℝ] ℝ} {ν d T b a c m M δ t : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- On a free interval of length d, the second coefficient changes by a.
The first is constant and can be of order 1/d. -/
def ramp (U V : Data Ω) (ν d a m : ℝ) : Data Ω :=
  (a / (ν*d)) • U + m • V

theorem ramp_valid (h : Pair dom E L U V) (ν d a m : ℝ) :
    ramp U V ν d a m ∈ valid dom :=
  (valid dom).add_mem ((valid dom).smul_mem _ h.one) ((valid dom).smul_mem _ h.two)

theorem ramp_level (h : Pair dom E L U V) (ν d a m : ℝ) :
    L (energy Ω (state dom (ramp U V ν d a m))) = m := by
  change L (energy Ω (reconstruction dom.curl_bijective
    ((a / (ν*d)) • U.1 + m • V.1))) = m
  have h₁ := h.zero
  have h₂ := h.coord.unit
  unfold state at h₁ h₂
  simp only [map_add,map_smul,h₁,h₂,smul_eq_mul,mul_zero,mul_one,zero_add]

theorem ramp_deriv (hν : 0 < ν) (hd : 0 < d) (U V : Data Ω) (a m t : ℝ) :
    HasDerivAt (fun s => (ramp U V ν d a (m+s*(a/d))).1)
      ((ν * (a/(ν*d))) • V.1) t := by
  have hs := ((((hasDerivAt_id' t).mul_const (a/d)).const_add m).smul_const V.1).const_add
    ((a/(ν*d)) • U.1)
  rw [one_mul] at hs
  rw [show ν * (a/(ν*d)) = a/d by field_simp]
  exact hs

theorem ramp_error (h : Pair dom E L U V) (hν : 0 < ν) (hd : 0 < d)
    (hm : |m| ≤ M) :
    ‖(4*d) • (drift ν (ramp U V ν d a m) - (ν * (a/(ν*d))) • V.1)‖ ≤
      4*d * (ν*M*‖V.2.2.2‖) := by
  rw [ramp,h.uu.drift h.uv h.vu h.vv h.next,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (by positivity),abs_mul,abs_of_pos hν]
  gcongr

def mild (ν a : ℝ) (U : Data Ω) : Prop := ‖(4*a/ν) • U.2.2.1‖ < 1/4

theorem mild_small (ν : ℝ) (U : Data Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, |a| < δ → mild ν a U := by
  have hc : Continuous (fun a : ℝ => ‖(4*a/ν) • U.2.2.1‖) :=
    (((continuous_const.mul continuous_id).div_const _).smul continuous_const).norm
  have he : ∀ᶠ a : ℝ in 𝓝 0, mild ν a U :=
    hc.continuousAt.eventually (gt_mem_nhds (a := (1:ℝ)/4) (by
      change ‖(4*(0:ℝ)/ν) • U.2.2.1‖ < _
      rw [norm_smul,mul_zero,zero_div,norm_zero,zero_mul]
      norm_num))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨δ,hδ,fun x hx => h (by simpa [Real.dist_eq] using hx)⟩

theorem ramp_size (hν : 0 < ν) (hd : 0 < d)
    (ha : mild ν a U) (hm : |m| ≤ M) (hv : 4*d*M*‖V.2.2.1‖ < 1/4) :
    2 * ‖(4*d) • (ramp U V ν d a m).2.2.1‖ + 1 ≤ 2 := by
  change 2 * ‖(4*d) • ((a/(ν*d)) • U.2.2.1 + m • V.2.2.1)‖ + 1 ≤ 2
  rw [smul_add,smul_smul,show 4*d*(a/(ν*d)) = 4*a/ν by field_simp]
  have h : ‖(4*d) • m • V.2.2.1‖ < 1/4 := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← mul_assoc]
    exact lt_of_le_of_lt (by gcongr) hv
  have hh := (norm_add_le _ _).trans_lt (add_lt_add ha h)
  linarith

theorem along (hd : 0 < d) (ht : t ∈ Icc (0:ℝ) d) (hm : |m| ≤ M) (ha : |a| < δ) :
    |m + t*(a/d)| ≤ M + δ := by
  refine (abs_add_le _ _).trans (add_le_add hm ?_)
  rw [abs_mul,abs_of_nonneg ht.1,abs_div,abs_of_pos hd]
  exact (mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ |a|/d)).trans
    (by rw [mul_div_cancel₀ _ hd.ne']; exact ha.le)

end Planar.Interior.DiskControl
