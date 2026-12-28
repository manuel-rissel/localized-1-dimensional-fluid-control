module
public import SingleControl.ConeHeatProfile
public import SingleControl.PulseFlowRate

/-! # Testing the spatial lift in the passive Dirichlet equation -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {z r : Scalar Ω} {D Y₀ : H Ω}

theorem smooth_ibp (hζ : ContDiff ℝ ∞ ζ) (hD : ⇑D =ᵐ[volume.restrict Ω] Spatial.gradient ζ)
    (hr : ⇑r =ᵐ[volume.restrict Ω] laplace ζ) (v : TestSpace Ω) :
    ⟪testGrad Ω v,D⟫_ℝ = -⟪v.val,r⟫_ℝ := by
  let q := representative Ω v
  have hq : Represents v.val q := representative_represents v
  obtain ⟨hq,k,hs,he⟩ := hq
  let F := fun a x : Plane => fderiv ℝ ζ x a
  let H := fun a x : Plane => fderiv ℝ (F a) x a
  have hd (a) : ContDiff ℝ ∞ (F a) :=
    (hζ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hc (a) : Continuous (H a) :=
    ((hd a).continuous_fderiv (by simp)).clm_apply continuous_const
  have hH (a x : Plane) : H a x = fderiv ℝ (fderiv ℝ ζ) x a a := by
    dsimp only [H,F]
    rw [fderiv_clm_apply
      ((hζ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      (differentiableAt_const _)]
    simp
  have h₁ (a) : IntegrableOn (fun x => q x * H a x) Ω :=
    ((hq.continuous.mul (hc a)).integrable_of_hasCompactSupport k.mul_right).integrableOn
  have h₂ (a) : IntegrableOn (fun x => fderiv ℝ q x a * F a x) Ω :=
    ((((hq.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      (hd a).continuous).integrable_of_hasCompactSupport (k.fderiv_apply ℝ a).mul_right).integrableOn
  have h₃ (a) : (∫ x in Ω, q x * H a x) =
      -(∫ x in Ω, fderiv ℝ q x a * F a x) := interior_ibp hq k hs (hd a) a
  have hp : ⟪v.val,r⟫_ℝ = ∫ x in Ω, q x * (H (1,0) x + H (0,1) x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he,hr] with x hx hy
    rw [Real.inner_apply,← hx,hy,hH,hH]
    simp [laplace,Pulse.Cartesian.Hess,mul_comm]
  rw [hp]
  simp only [mul_add]
  rw [integral_add (h₁ _) (h₁ _),h₃,h₃,← neg_add,neg_neg,← integral_add (h₂ _) (h₂ _),
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hD,gradTest_ae Ω q hq k] with x hx hy
  change ⟪gradTest Ω q hq k x,D x⟫_ℝ = _
  rw [hx,hy]
  simp [PiLp.inner_apply,Fin.sum_univ_two,F,mul_comm]

theorem smooth_advection (h : Domain Ω Γ) (ha : Field M Y) (hζ : ContDiff ℝ ∞ ζ)
    (hz : ⇑z =ᵐ[volume.restrict Ω] ζ)
    (hr : ⇑r =ᵐ[volume.restrict Ω] fun x => fderiv ℝ ζ x (Y x)) (v : TestSpace Ω) :
    ⟪testGrad Ω v,M z⟫_ℝ = -⟪v.val,r⟫_ℝ := by
  obtain ⟨V,hV,hdiv⟩ := ha.multiplier
  let q := representative Ω v
  have hq : Represents v.val q := representative_represents v
  obtain ⟨hq,k,hs,he⟩ := hq
  have hr' : ⇑r =ᵐ[volume.restrict Ω] fun x => ⟪Spatial.gradient ζ x,V x⟫_ℝ := by
    let one : Plane → ℝ := fun _ => 1
    have ho : Continuous one := continuous_const
    filter_upwards [hr,hV (read h ho),read_ae h ho,ha.acts (read h ho)] with x hx hv hz' ha'
    have hh : V x = vector (Y x) := by
      simpa only [hz',one,one_smul] using hv.symm.trans ha'
    rw [hh,real_inner_comm,Planar.WallData.gradient_pair,hx]
  have hk : HasCompactSupport (q*ζ) := k.mul_right
  have hd := hdiv (q*ζ) (hq.mul hζ) hk (tsupport_mul_subset_left.trans hs)
  rw [← add_eq_zero_iff_eq_neg,← hd,L2.inner_def,L2.inner_def,L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [gradTest_ae Ω q hq k,hV z,he,hz,hr',gradTest_ae Ω (q*ζ) (hq.mul hζ) hk]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  change ⟪gradTest Ω q hq k x,M z x⟫_ℝ + _ = _
  rw [h₁,h₂,← h₃,h₄,h₅,h₆,Real.inner_apply,real_inner_smul_right]
  have hh := ((hq.differentiable (by simp) x).hasFDerivAt.mul
    (hζ.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (q*ζ) x = _ at hh
  simp [Spatial.gradient,hh,PiLp.inner_apply,Fin.sum_univ_two]
  ring

end SingleControl.Cone.Passive
