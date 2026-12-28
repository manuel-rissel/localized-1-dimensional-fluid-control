module
public import SingleControl.AppendixWallBarrierTrace
public import SingleControl.DriftCompareTruncation

/-! Energy solutions with no smoothness imposed on their traces. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Wall.Kinetic SingleControl.DriftCompare SingleControl.AppendixWall
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {φ : Plane → ℝ} {x : Plane}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
local notation "μ" => volume.restrict Ω

theorem parts_iff (i : Fin 2) {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    (hk : HasCompactSupport q) :
    ∃ g f : Scalar Ω, ∀ (u : Scalar Ω) (G : H Ω), Parts u G i q ↔
      ⟪g,u⟫_ℝ = -⟪f,component Ω i G⟫_ℝ := by
  have hf : MemLp (fun x => fderiv ℝ q x (axis i)) 2 μ :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ _)
  have hp : MemLp q 2 μ := hq.continuous.memLp_of_hasCompactSupport hk
  refine ⟨hf.toLp _,hp.toLp _,fun u G => ?_⟩
  unfold Parts
  rw [L2.inner_def,L2.inner_def]
  apply iff_of_eq
  congr 1
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx,mul_comm]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp,component_ae Ω i G] with x hx he
    rw [Real.inner_apply,hx,he,mul_comm]

theorem subtract {u v : Scalar Ω} {G H : LocalizedBoundary.Spatial.H Ω}
    (hu : Interior u G) (hv : Interior v H) : Interior (u-v) (G-H) := by
  intro i q hq hk hs
  obtain ⟨g,f,he⟩ := parts_iff (Ω := Ω) i hq hk
  rw [he,map_sub,inner_sub_right,inner_sub_right,(he _ _).mp (hu i q hq hk hs),
    (he _ _).mp (hv i q hq hk hs),neg_sub]
  abel

theorem negate {u : Scalar Ω} {G : H Ω} (hu : Interior u G) : Interior (-u) (-G) := by
  intro i q hq hk hs
  obtain ⟨g,f,he⟩ := parts_iff (Ω := Ω) i hq hk
  rw [he,map_neg,inner_neg_right,inner_neg_right,(he _ _).mp (hu i q hq hk hs)]

theorem smooth {u : Scalar Ω} {G : H Ω} (hφ : ContDiff ℝ ∞ φ)
    (he : ∀ᵐ y ∂μ, u y = φ y ∧ G y = gradient φ y) : Interior u G := by
  intro i q hq hk hs
  have ha : (∫ x in Ω, u x * fderiv ℝ q x (axis i)) =
      (∫ x in Ω, fderiv ℝ q x (axis i) * φ x) := by
    apply integral_congr_ae
    filter_upwards [he] with x hx using by rw [hx.1,mul_comm]
  unfold Parts
  rw [ha,eq_neg_iff_add_eq_zero,add_comm,add_eq_zero_iff_eq_neg,← interior_ibp hq hk hs hφ]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx.2,mul_comm]
  fin_cases i <;> simp [axis]

structure Path (κ S : ℝ) (D : ℝ → Scalar Ω →L[ℝ] H Ω) (z : ℝ → Scalar Ω)
    (W : ℝ → H Ω) : Prop where
  continuous : ContinuousOn z (Icc 0 S)
  gradient : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) S)), Interior (z t) (W t)
  dissipation : MemLp W 2 (volume.restrict (Icc (0:ℝ) S))
  drift : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) S)), DriftMultiplier (D t)
  bound : MemLp D 2 (volume.restrict (Icc (0:ℝ) S))
  equation : WeakFlux S z (fun t => D t (z t) - κ • W t)

theorem Path.flux (p : Path κ S D z W) : MemLp (fun t => D t (z t) - κ • W t) 2 τ :=
  (drift_memLp p.bound p.continuous).sub (p.dissipation.const_smul κ)

theorem Path.neg (p : Path κ S D z W) : Path κ S D (-z) (-W) := by
  refine ⟨p.continuous.neg,p.gradient.mono fun _ h => negate h,p.dissipation.neg,p.drift,p.bound,?_⟩
  intro q t ht
  simp_rw [Pi.neg_apply,map_neg,smul_neg,← neg_sub',intervalIntegral.integral_neg,
    inner_neg_right,p.equation q t ht]

end SingleControl.AppendixEstimates.Passage
