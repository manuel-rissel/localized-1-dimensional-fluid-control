module
public import Boundary.ReferenceWindow

/-!
# Quantitative windows for the reversal

Choose the radius proportional to the sum of the accumulated drift
error and the fourth root of the time scale. After contraction along
the reference path the radius still absorbs the drift error. Its
square dominates the square root of the scale, giving exponential
decay with exponent proportional to the inverse square root.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology

private theorem reversal_scale {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 2 * (δ*ν) ≤ Real.sqrt δ ∧
      ((3/4)/ν / Real.sqrt δ) * (δ*ν) ≤ (3/4) * Real.sqrt δ := by
  have ht : Tendsto (fun δ : ℝ => Real.sqrt δ * (2*ν)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).mul_const (2*ν)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)] with δ hδ h
  have hpos : 0 < δ := hδ
  constructor
  · calc
      2 * (δ*ν) = Real.sqrt δ * (Real.sqrt δ * (2*ν)) := by
        rw [← mul_assoc (Real.sqrt δ),Real.mul_self_sqrt hpos.le]
        ring
      _ ≤ Real.sqrt δ := mul_le_of_le_one_right (Real.sqrt_nonneg _) h.le
  · rw [div_mul_eq_mul_div,div_le_iff₀ (Real.sqrt_pos.mpr hpos),
      mul_assoc (3/4 : ℝ),Real.mul_self_sqrt hpos.le]
    exact le_of_eq (by rw [mul_comm δ ν,← mul_assoc,div_mul_cancel₀ _ hν.ne'])

theorem ReversalGeometry.windows {Ω : Set Plane} (ho : IsOpen Ω) {V : ℝ → Plane → Vec}
    {D : ℝ → Drift Ω} {e : ℝ → ℝ → ℝ} {C S ν : ℝ} {f : ℝ → Plane → ℝ}
    (hg : ReversalGeometry Ω S V f) (hν : 0 < ν) (hS : 0 < S) (hC : 0 ≤ C)
    (hd : ∀ᶠ δ in 𝓝[>] 0, NearDrift (D δ) V (e δ) C S) :
    ReversalWindows ν S D f e := by
  obtain ⟨L,R,H,_,hR,hH,hgeo⟩ := hg
  let B := Real.exp (-((3+L)*S)) / 2
  let A := (1+C) / B
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; positivity
  have hBA : B * A = 1+C := mul_div_cancel₀ _ hB.ne'
  refine ⟨R/A,H*A,(3/4)/ν,div_pos hR hA,mul_nonneg hH hA.le,by positivity,?_⟩
  filter_upwards [hd,reversal_scale hν,self_mem_nhdsWithin] with δ hnear hscale hδ
  have hpos : 0 < δ := hδ
  have window (T : ℝ) (ht : T ∈ Icc 0 S)
      (hs : accumulated (e δ) T + fourthRoot δ < R/A) :
      let q := A * (accumulated (e δ) T + fourthRoot δ)
      0 < q ∧ q < R ∧ ∀ x : Plane, Sees Ω V T 0 f x 0 0 L q →
        PathWindow (D δ) (δ*ν) T 0 f x 0 0 ((3/4)/ν / Real.sqrt δ) := by
    intro q
    have hi : 0 ≤ accumulated (e δ) T :=
      intervalIntegral.integral_nonneg_of_ae_restrict ht.1
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
          (hnear.2.mono fun _ h => h.1))
    have hf : 0 < fourthRoot δ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpos)
    have hq : 0 < q := mul_pos hA (add_pos_of_nonneg_of_pos hi hf)
    have he : C * accumulated (e δ) T ≤ B * q := by
      unfold q
      rw [← mul_assoc,hBA]
      exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (le_add_of_nonneg_right hf.le) hi (by positivity)
    have hw : fourthRoot δ ≤ B * q := by
      unfold q
      rw [← mul_assoc,hBA]
      exact (le_add_of_nonneg_left hi).trans (le_mul_of_one_le_left
        (add_nonneg hi hf.le) (le_add_of_nonneg_right hC))
    have hk : Real.sqrt δ ≤ (B * q)^2 := by
      calc
        Real.sqrt δ = (fourthRoot δ)^2 := (Real.sq_sqrt (Real.sqrt_nonneg δ)).symm
        _ ≤ (B*q)^2 := pow_le_pow_left₀ hf.le hw 2
    refine ⟨hq,(lt_div_iff₀' hA).mp hs,fun x hx => ?_⟩
    exact Sees.window ho hx hnear ht.2 hC hq he (hscale.1.trans hk)
      (hscale.2.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) (mul_pos hpos hν)
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with T ht
    intro hs
    obtain ⟨hq,hqR,hw⟩ := window T ht hs
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    intro hdist
    rw [mul_assoc] at hdist
    exact hw x ((hgeo _ hq hqR).1 T ht x hx hdist)
  · intro hs
    obtain ⟨hq,hqR,hw⟩ := window S (right_mem_Icc.mpr hS.le) hs
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact hw x ((hgeo _ hq hqR).2 x hx)

end LocalizedBoundary
