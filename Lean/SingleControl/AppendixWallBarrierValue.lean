module
public import Boundary.TubeBarrier
public import Mathlib.MeasureTheory.Integral.Average

/-! # The value at a Lebesgue point from a continuous bound almost everywhere -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Real
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
  {φ ψ : Plane → ℝ} {x : Plane}

def roundBall (x : Plane) (r : ℝ) : Set Plane :=
  vectorEquiv ⁻¹' Metric.ball (vectorEquiv x) r

/-- Convergence of averages over Euclidean disks. This is weaker than requiring
mean absolute oscillations from `c` to tend to zero. -/
def PointValue (u : Scalar Ω) (x : Plane) (c : ℝ) : Prop :=
  Tendsto (fun r : ℝ => ⨍ y in roundBall x r, u y) (𝓝[>] 0) (𝓝 c)

private theorem average_bound {u : Scalar Ω} {r C : ℝ} (hC : 0 ≤ C)
    (dom : Domain Ω Γ) (hs : roundBall x r ⊆ Ω)
    (h : ∀ᵐ y ∂volume.restrict (roundBall x r), ‖u y‖ ≤ C) :
    ‖⨍ y in roundBall x r, u y‖ ≤ C := by
  have ht : volume (roundBall x r) < ⊤ :=
    (measure_mono hs).trans_lt dom.bounded.measure_lt_top
  rw [setAverage_eq,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const_ae ht h)
    (by positivity)).trans ?_
  by_cases hm : volume.real (roundBall x r) = 0
  · simpa only [hm,inv_zero,zero_mul] using hC
  rw [mul_left_comm,inv_mul_cancel₀ hm,mul_one]

theorem PointValue.le {u : Scalar Ω} {c : ℝ} (h : PointValue u x c) (dom : Domain Ω Γ)
    (hx : x ∈ Ω) (hc : Continuous φ)
    (hφ : ∀ᵐ y ∂volume.restrict Ω, |u y| ≤ φ y) : |c| ≤ φ x := by
  by_contra! hlt
  obtain ⟨d,hd,hd'⟩ := exists_between hlt
  let U := Ω ∩ {y | φ y < d}
  have hu : U ∈ 𝓝 x := inter_mem (dom.isOpen.mem_nhds hx) (hc.continuousAt (gt_mem_nhds hd))
  have he : vectorEquiv.symm ⁻¹' U ∈ 𝓝 (vectorEquiv x) :=
    vectorEquiv.symm.continuous.continuousAt (by simpa using hu)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  refine hd'.not_ge ?_
  rw [← Real.norm_eq_abs]
  refine le_of_tendsto (show Tendsto (fun r : ℝ => ‖⨍ y in roundBall x r, u y‖)
    (𝓝[>] 0) (𝓝 ‖c‖) from Tendsto.norm h) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have hi : roundBall x s ⊆ U := fun y hy => by
    have : vectorEquiv.symm (vectorEquiv y) ∈ U := hr' (Metric.ball_subset_ball hs.2.le hy)
    simpa using this
  have hsub := hi.trans inter_subset_left
  have ho : IsOpen (roundBall x s) := Metric.isOpen_ball.preimage vectorEquiv.continuous
  have hb : ∀ᵐ y ∂volume.restrict (roundBall x s), ‖u y‖ ≤ d := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hφ,ae_restrict_mem ho.measurableSet]
      with y hv hy
    rw [Real.norm_eq_abs]
    exact hv.trans (le_of_lt (hi hy).2)
  have hn := (ho.measure_pos volume (show (roundBall x s).Nonempty from ⟨x,Metric.mem_ball_self hs.1⟩))
  have : (ae (volume.restrict (roundBall x s))).NeBot := by
    rw [ae_neBot,Ne,Measure.restrict_eq_zero]
    exact hn.ne'
  obtain ⟨y,hy⟩ := hb.exists
  exact average_bound ((norm_nonneg _).trans hy) dom hsub hb

end SingleControl.AppendixWall
